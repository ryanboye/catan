var express = require("express");
var http = require("http");
var WebSocket = require("ws");
var crypto = require("crypto");
var vm = require("vm");
var fs = require("fs");
var path = require("path");
var Database = require("better-sqlite3");

var app = express();
var server = http.createServer(app);
var wss = new WebSocket.Server({ noServer: true });

var PORT = 8080;
var MAX_PLAYERS = 4;
var TICK_MS = 1000;
var GAME_DELAY_MS = 5000;
var VP_TO_WIN = 10;
var UPLOAD_PASSWORD = process.env.BOT_UPLOAD_PASSWORD;
if (!UPLOAD_PASSWORD) { console.error("BOT_UPLOAD_PASSWORD env var required"); process.exit(1); }
var DB_PATH = path.join(__dirname, "data", "catan.db");
var BOTS_DIR = path.join(__dirname, "data", "bots");
var BOTS_VERSIONS_DIR = path.join(__dirname, "data", "bots_versions");
var ROTATION_PATH = path.join(__dirname, "data", "rotation.json");

var PLAYER_COLORS = ["#ef4444", "#3b82f6", "#22c55e", "#eab308"];
var RESOURCE_TYPES = ["wood", "brick", "sheep", "wheat", "ore"];
var RESOURCE_COLORS = { wood: "#228B22", brick: "#B22222", sheep: "#90EE90", wheat: "#DAA520", ore: "#808080", desert: "#D2B48C" };

// Building costs
var COSTS = {
  road: { wood: 1, brick: 1 },
  settlement: { wood: 1, brick: 1, sheep: 1, wheat: 1 },
  city: { wheat: 2, ore: 3 }
};

// Standard Catan hex layout: 19 land hexes using axial coordinates
// Ring 0 (center): 1 hex, Ring 1: 6 hexes, Ring 2: 12 hexes
var HEX_COORDS = [];
// Ring 0
HEX_COORDS.push({ q: 0, r: 0 });
// Ring 1
var DIRS = [{ q: 1, r: 0 }, { q: 0, r: 1 }, { q: -1, r: 1 }, { q: -1, r: 0 }, { q: 0, r: -1 }, { q: 1, r: -1 }];
for (var i = 0; i < 6; i++) {
  HEX_COORDS.push({ q: DIRS[i].q, r: DIRS[i].r });
}
// Ring 2
var ring2 = [
  { q: 2, r: 0 }, { q: 1, r: 1 }, { q: 0, r: 2 }, { q: -1, r: 2 }, { q: -2, r: 2 }, { q: -2, r: 1 },
  { q: -2, r: 0 }, { q: -1, r: -1 }, { q: 0, r: -2 }, { q: 1, r: -2 }, { q: 2, r: -2 }, { q: 2, r: -1 }
];
for (var i = 0; i < ring2.length; i++) {
  HEX_COORDS.push(ring2[i]);
}

// Standard resource distribution: 4 wood, 4 sheep, 4 wheat, 3 brick, 3 ore, 1 desert
var RESOURCE_DIST = [
  "wood", "wood", "wood", "wood",
  "sheep", "sheep", "sheep", "sheep",
  "wheat", "wheat", "wheat", "wheat",
  "brick", "brick", "brick",
  "ore", "ore", "ore",
  "desert"
];

// Number tokens (standard Catan, no 7 on tokens)
var NUMBER_TOKENS = [2, 3, 3, 4, 4, 5, 5, 6, 6, 8, 8, 9, 9, 10, 10, 11, 11, 12];

// Ensure data directories
if (!fs.existsSync(path.join(__dirname, "data"))) fs.mkdirSync(path.join(__dirname, "data"));
if (!fs.existsSync(BOTS_DIR)) fs.mkdirSync(BOTS_DIR, { recursive: true });
if (!fs.existsSync(BOTS_VERSIONS_DIR)) fs.mkdirSync(BOTS_VERSIONS_DIR, { recursive: true });

// SQLite setup
var db = new Database(DB_PATH);
db.pragma("journal_mode = WAL");
db.exec("CREATE TABLE IF NOT EXISTS games (id TEXT PRIMARY KEY, date TEXT NOT NULL, players TEXT NOT NULL, winner TEXT, reason TEXT, ticks INTEGER)");

// ============ HEX / VERTEX / EDGE TOPOLOGY ============

// Each hex has 6 vertices and 6 edges.
// Vertices are shared between hexes. We identify vertices by sorting the set of adjacent hex indices.
// A vertex is at the intersection of 2 or 3 hexes.
// An edge connects two adjacent vertices.

function hexKey(q, r) { return q + "," + r; }

// Get the 6 corner directions for a hex (pointy-top orientation)
// Each vertex of a hex is shared with up to 2 other hexes.
// We define vertices by their position relative to hex centers.
// For pointy-top hexes, the 6 vertices are at angles 0,60,120,180,240,300 degrees.

// We'll build a canonical vertex/edge index for the whole board.
function buildTopology(hexes) {
  var vertexMap = new Map(); // key -> vertexIndex
  var edgeMap = new Map(); // key -> edgeIndex
  var vertices = []; // {id, hexes: [hexIdx...], x, y}
  var edges = []; // {id, vertices: [v1, v2], hexes: [hexIdx...]}

  var hexByKey = new Map();
  for (var hi = 0; hi < hexes.length; hi++) {
    hexByKey.set(hexKey(hexes[hi].q, hexes[hi].r), hi);
  }

  // For pointy-top hex with axial coords (q, r), the pixel center is:
  // x = sqrt(3) * (q + r/2), y = 3/2 * r
  // The 6 vertices are offset from center by:
  // angle = 60*i + 30 degrees for pointy-top
  var sqrt3 = Math.sqrt(3);
  function hexCenter(q, r) {
    return { x: sqrt3 * (q + r / 2.0), y: 1.5 * r };
  }

  // Vertex offsets for unit hex (pointy-top)
  var vertexOffsets = [];
  for (var vi = 0; vi < 6; vi++) {
    var angle = Math.PI / 180 * (60 * vi + 30);
    vertexOffsets.push({ dx: Math.cos(angle), dy: Math.sin(angle) });
  }

  // Build vertex positions for each hex, dedup by rounding
  var ROUND = 1000;
  function vKey(x, y) {
    return Math.round(x * ROUND) + "," + Math.round(y * ROUND);
  }

  // For each hex, compute its 6 vertex positions
  var hexVertices = []; // hexVertices[hexIdx] = [v0, v1, v2, v3, v4, v5]
  for (var hi = 0; hi < hexes.length; hi++) {
    var c = hexCenter(hexes[hi].q, hexes[hi].r);
    var verts = [];
    for (var vi = 0; vi < 6; vi++) {
      var vx = c.x + vertexOffsets[vi].dx;
      var vy = c.y + vertexOffsets[vi].dy;
      var key = vKey(vx, vy);
      if (!vertexMap.has(key)) {
        var idx = vertices.length;
        vertexMap.set(key, idx);
        vertices.push({ id: idx, x: vx, y: vy, hexes: [], adjacentVertices: [], adjacentEdges: [] });
      }
      var vertIdx = vertexMap.get(key);
      if (vertices[vertIdx].hexes.indexOf(hi) === -1) {
        vertices[vertIdx].hexes.push(hi);
      }
      verts.push(vertIdx);
    }
    hexVertices.push(verts);
  }

  // Build edges from hex vertex pairs
  for (var hi = 0; hi < hexes.length; hi++) {
    var verts = hexVertices[hi];
    for (var vi = 0; vi < 6; vi++) {
      var v1 = verts[vi];
      var v2 = verts[(vi + 1) % 6];
      var eKey = Math.min(v1, v2) + "-" + Math.max(v1, v2);
      if (!edgeMap.has(eKey)) {
        var idx = edges.length;
        edgeMap.set(eKey, idx);
        edges.push({ id: idx, vertices: [v1, v2], hexes: [] });
        // Link vertices to each other
        if (vertices[v1].adjacentVertices.indexOf(v2) === -1) vertices[v1].adjacentVertices.push(v2);
        if (vertices[v2].adjacentVertices.indexOf(v1) === -1) vertices[v2].adjacentVertices.push(v1);
        // Link vertices to edge
        vertices[v1].adjacentEdges.push(idx);
        vertices[v2].adjacentEdges.push(idx);
      }
      var edgeIdx = edgeMap.get(eKey);
      if (edges[edgeIdx].hexes.indexOf(hi) === -1) {
        edges[edgeIdx].hexes.push(hi);
      }
    }
  }

  return { vertices: vertices, edges: edges, hexVertices: hexVertices, hexByKey: hexByKey };
}

// ============ BOARD GENERATION ============

function generateBoard() {
  // Shuffle resources
  var resources = RESOURCE_DIST.slice();
  shuffle(resources);

  // Shuffle number tokens
  var numbers = NUMBER_TOKENS.slice();
  shuffle(numbers);

  var hexes = [];
  var numberIdx = 0;
  for (var i = 0; i < HEX_COORDS.length; i++) {
    var resource = resources[i];
    var num = 0;
    if (resource !== "desert") {
      num = numbers[numberIdx++];
    }
    hexes.push({
      id: i,
      q: HEX_COORDS[i].q,
      r: HEX_COORDS[i].r,
      resource: resource,
      number: num
    });
  }

  var topo = buildTopology(hexes);

  // Find desert hex for initial robber placement
  var robberHex = 0;
  for (var i = 0; i < hexes.length; i++) {
    if (hexes[i].resource === "desert") { robberHex = i; break; }
  }

  return {
    hexes: hexes,
    vertices: topo.vertices,
    edges: topo.edges,
    hexVertices: topo.hexVertices,
    hexByKey: topo.hexByKey,
    robberHex: robberHex
  };
}

function shuffle(arr) {
  for (var i = arr.length - 1; i > 0; i--) {
    var j = Math.floor(Math.random() * (i + 1));
    var tmp = arr[i]; arr[i] = arr[j]; arr[j] = tmp;
  }
  return arr;
}

// ============ GAME STATE ============

var game = null;
var gameTimer = null;

function emptyResources() {
  return { wood: 0, brick: 0, sheep: 0, wheat: 0, ore: 0 };
}

function createGame() {
  var bots = loadBots();
  if (bots.length < 2) {
    console.log("Need at least 2 bots. Have " + bots.length);
    return null;
  }

  var activeBots = selectBotsForGame(bots);
  shuffle(activeBots);

  var board = generateBoard();
  var players = [];
  for (var i = 0; i < activeBots.length; i++) {
    players.push({
      name: activeBots[i].name,
      color: PLAYER_COLORS[i],
      code: activeBots[i].code,
      resources: emptyResources(),
      roads: [],        // edge indices
      settlements: [],  // vertex indices
      cities: [],       // vertex indices
      victoryPoints: 0,
      hasLongestRoad: false,
      roadLength: 0
    });
  }

  // vertexOwner[vertexId] = { player: idx, type: "settlement"|"city" } or null
  var vertexOwner = new Array(board.vertices.length).fill(null);
  // edgeOwner[edgeId] = playerIndex or null
  var edgeOwner = new Array(board.edges.length).fill(null);

  return {
    id: crypto.randomUUID(),
    turn: 0,
    phase: "setup_settlement_1", // setup phases, then "main"
    setupPlayerIndex: 0,
    setupDirection: 1, // 1 for forward, -1 for reverse
    board: board,
    players: players,
    vertexOwner: vertexOwner,
    edgeOwner: edgeOwner,
    robberHex: board.robberHex,
    diceRoll: null,
    log: [],
    winner: null,
    winReason: null,
    longestRoadPlayer: null,
    longestRoadLength: 0
  };
}

// ============ RESOURCE / BUILDING HELPERS ============

function canAfford(player, cost) {
  for (var r in cost) {
    if ((player.resources[r] || 0) < cost[r]) return false;
  }
  return true;
}

function deductCost(player, cost) {
  for (var r in cost) {
    player.resources[r] -= cost[r];
  }
}

function totalResources(player) {
  var total = 0;
  for (var r of RESOURCE_TYPES) total += player.resources[r] || 0;
  return total;
}

// Check if a vertex is valid for settlement placement (distance rule: no adjacent settlements)
function canPlaceSettlement(vertexId, playerIndex, isSetup) {
  if (game.vertexOwner[vertexId] !== null) return false;

  // Distance rule: no adjacent vertex can have a building
  var adj = game.board.vertices[vertexId].adjacentVertices;
  for (var i = 0; i < adj.length; i++) {
    if (game.vertexOwner[adj[i]] !== null) return false;
  }

  // During setup, settlement can go anywhere valid on the board
  if (isSetup) return true;

  // During main game, must be connected to player's road network
  var adjEdges = game.board.vertices[vertexId].adjacentEdges;
  for (var i = 0; i < adjEdges.length; i++) {
    if (game.edgeOwner[adjEdges[i]] === playerIndex) return true;
  }
  return false;
}

// Check if an edge is valid for road placement
function canPlaceRoad(edgeId, playerIndex, isSetup, lastSettlement) {
  if (game.edgeOwner[edgeId] !== null) return false;

  var v1 = game.board.edges[edgeId].vertices[0];
  var v2 = game.board.edges[edgeId].vertices[1];

  // During setup, road must be adjacent to the just-placed settlement
  if (isSetup && lastSettlement !== undefined) {
    return v1 === lastSettlement || v2 === lastSettlement;
  }

  // Must connect to player's existing road or building
  // Check if either endpoint has player's building
  if (game.vertexOwner[v1] && game.vertexOwner[v1].player === playerIndex) return true;
  if (game.vertexOwner[v2] && game.vertexOwner[v2].player === playerIndex) return true;

  // Check if either endpoint connects to player's road
  var v1Edges = game.board.vertices[v1].adjacentEdges;
  for (var i = 0; i < v1Edges.length; i++) {
    if (v1Edges[i] !== edgeId && game.edgeOwner[v1Edges[i]] === playerIndex) {
      // Make sure there's no opponent building blocking at this vertex
      if (!game.vertexOwner[v1] || game.vertexOwner[v1].player === playerIndex) return true;
    }
  }
  var v2Edges = game.board.vertices[v2].adjacentEdges;
  for (var i = 0; i < v2Edges.length; i++) {
    if (v2Edges[i] !== edgeId && game.edgeOwner[v2Edges[i]] === playerIndex) {
      if (!game.vertexOwner[v2] || game.vertexOwner[v2].player === playerIndex) return true;
    }
  }
  return false;
}

function canUpgradeToCity(vertexId, playerIndex) {
  var owner = game.vertexOwner[vertexId];
  return owner && owner.player === playerIndex && owner.type === "settlement";
}

// Get legal settlement placements
function getLegalSettlements(playerIndex, isSetup) {
  var legal = [];
  for (var v = 0; v < game.board.vertices.length; v++) {
    if (canPlaceSettlement(v, playerIndex, isSetup)) legal.push(v);
  }
  return legal;
}

// Get legal road placements
function getLegalRoads(playerIndex, isSetup, lastSettlement) {
  var legal = [];
  for (var e = 0; e < game.board.edges.length; e++) {
    if (canPlaceRoad(e, playerIndex, isSetup, lastSettlement)) legal.push(e);
  }
  return legal;
}

// Get legal city upgrades
function getLegalCities(playerIndex) {
  var legal = [];
  for (var v = 0; v < game.players[playerIndex].settlements.length; v++) {
    var vid = game.players[playerIndex].settlements[v];
    if (canUpgradeToCity(vid, playerIndex)) legal.push(vid);
  }
  return legal;
}

// Calculate longest road for a player using DFS
function calculateLongestRoad(playerIndex) {
  var playerRoads = game.players[playerIndex].roads;
  if (playerRoads.length === 0) return 0;

  // Build adjacency: for each vertex, which of this player's edges connect to it
  var vertexEdges = new Map();
  for (var i = 0; i < playerRoads.length; i++) {
    var edge = game.board.edges[playerRoads[i]];
    var v1 = edge.vertices[0], v2 = edge.vertices[1];
    if (!vertexEdges.has(v1)) vertexEdges.set(v1, []);
    if (!vertexEdges.has(v2)) vertexEdges.set(v2, []);
    vertexEdges.get(v1).push(playerRoads[i]);
    vertexEdges.get(v2).push(playerRoads[i]);
  }

  var longest = 0;

  function dfs(vertex, visited, length) {
    if (length > longest) longest = length;
    var adj = vertexEdges.get(vertex) || [];
    for (var i = 0; i < adj.length; i++) {
      if (visited.has(adj[i])) continue;
      var edge = game.board.edges[adj[i]];
      var next = edge.vertices[0] === vertex ? edge.vertices[1] : edge.vertices[0];
      // Blocked by opponent building
      var owner = game.vertexOwner[next];
      if (owner && owner.player !== playerIndex) continue;
      visited.add(adj[i]);
      dfs(next, visited, length + 1);
      visited.delete(adj[i]);
    }
  }

  // Start DFS from each vertex that has player roads
  for (var [vertex] of vertexEdges) {
    dfs(vertex, new Set(), 0);
  }

  return longest;
}

function updateLongestRoad() {
  // Recalculate all road lengths from scratch
  var bestPlayer = null;
  var bestLen = 0;

  for (var i = 0; i < game.players.length; i++) {
    var len = calculateLongestRoad(i);
    game.players[i].roadLength = len;
    if (len >= 5 && len > bestLen) {
      bestLen = len;
      bestPlayer = i;
    } else if (len >= 5 && len === bestLen && game.longestRoadPlayer === i) {
      // Tie goes to current holder
      bestPlayer = i;
    }
  }

  // If current holder's road dropped below 5 or below another player, revoke
  if (game.longestRoadPlayer !== null && bestPlayer !== game.longestRoadPlayer) {
    game.players[game.longestRoadPlayer].victoryPoints -= 2;
    game.players[game.longestRoadPlayer].hasLongestRoad = false;
    if (bestPlayer !== null) {
      game.longestRoadPlayer = bestPlayer;
      game.longestRoadLength = bestLen;
      game.players[bestPlayer].victoryPoints += 2;
      game.players[bestPlayer].hasLongestRoad = true;
      addLog(game.players[bestPlayer].name + " takes Longest Road (" + bestLen + ")");
    } else {
      addLog(game.players[game.longestRoadPlayer].name + " loses Longest Road");
      game.longestRoadPlayer = null;
      game.longestRoadLength = 0;
    }
  } else if (game.longestRoadPlayer === null && bestPlayer !== null) {
    game.longestRoadPlayer = bestPlayer;
    game.longestRoadLength = bestLen;
    game.players[bestPlayer].victoryPoints += 2;
    game.players[bestPlayer].hasLongestRoad = true;
    addLog(game.players[bestPlayer].name + " takes Longest Road (" + bestLen + ")");
  } else if (game.longestRoadPlayer !== null && game.longestRoadPlayer === bestPlayer) {
    // Update length even if same player
    game.longestRoadLength = bestLen;
  }
}

function recalcVP(playerIndex) {
  var p = game.players[playerIndex];
  p.victoryPoints = p.settlements.length + p.cities.length * 2 + (p.hasLongestRoad ? 2 : 0);
}

function addLog(msg) {
  game.log.push({ turn: game.turn, msg: msg });
  if (game.log.length > 100) game.log.shift();
}

// ============ DICE & RESOURCES ============

function rollDice() {
  return Math.floor(Math.random() * 6) + 1 + Math.floor(Math.random() * 6) + 1;
}

function distributeResources(roll) {
  for (var hi = 0; hi < game.board.hexes.length; hi++) {
    var hex = game.board.hexes[hi];
    if (hex.number !== roll || hex.resource === "desert" || hi === game.robberHex) continue;

    // Find vertices of this hex
    var hexVerts = game.board.hexVertices[hi];
    for (var vi = 0; vi < hexVerts.length; vi++) {
      var owner = game.vertexOwner[hexVerts[vi]];
      if (owner) {
        var amount = owner.type === "city" ? 2 : 1;
        game.players[owner.player].resources[hex.resource] += amount;
      }
    }
  }
}

function handleRobber(currentPlayer) {
  // On 7: each player with >7 cards discards half
  for (var i = 0; i < game.players.length; i++) {
    var total = totalResources(game.players[i]);
    if (total > 7) {
      var discard = Math.floor(total / 2);
      // Discard randomly
      var pool = [];
      for (var r of RESOURCE_TYPES) {
        for (var c = 0; c < game.players[i].resources[r]; c++) pool.push(r);
      }
      shuffle(pool);
      for (var d = 0; d < discard; d++) {
        game.players[i].resources[pool[d]]--;
      }
    }
  }
}

function stealFromAdjacentPlayer(currentPlayer, hexIdx) {
  // Find opponents with buildings adjacent to the robber hex
  var hexVerts = game.board.hexVertices[hexIdx];
  var stealCandidates = new Set();
  for (var vi = 0; vi < hexVerts.length; vi++) {
    var owner = game.vertexOwner[hexVerts[vi]];
    if (owner && owner.player !== currentPlayer && totalResources(game.players[owner.player]) > 0) {
      stealCandidates.add(owner.player);
    }
  }
  if (stealCandidates.size === 0) return;

  // Pick a random opponent to steal from
  var candidates = Array.from(stealCandidates);
  var victim = candidates[Math.floor(Math.random() * candidates.length)];
  var victimPlayer = game.players[victim];

  // Pick a random resource from the victim
  var pool = [];
  for (var r of RESOURCE_TYPES) {
    for (var c = 0; c < victimPlayer.resources[r]; c++) pool.push(r);
  }
  if (pool.length === 0) return;
  var stolen = pool[Math.floor(Math.random() * pool.length)];
  victimPlayer.resources[stolen]--;
  game.players[currentPlayer].resources[stolen]++;
  addLog(game.players[currentPlayer].name + " steals from " + victimPlayer.name);
}

// ============ BOT MANAGEMENT (botchess pattern) ============

function listBots() {
  try {
    var files = fs.readdirSync(BOTS_DIR).filter(function(f) { return f.endsWith(".js"); });
    return files.map(function(f) {
      var name = f.replace(/\.js$/, "");
      var code = fs.readFileSync(path.join(BOTS_DIR, f), "utf8");
      var stat = fs.statSync(path.join(BOTS_DIR, f));
      var versions = listBotVersions(name);
      return { name: name, code: code, updated: stat.mtime.toISOString(), size: code.length, versions: versions.length };
    });
  } catch (e) { return []; }
}

function loadBots() {
  return listBots();
}

function getBot(name) {
  var filePath = path.join(BOTS_DIR, name + ".js");
  try {
    return fs.readFileSync(filePath, "utf8");
  } catch (e) { return null; }
}

function listBotVersions(name) {
  var botDir = path.join(BOTS_VERSIONS_DIR, name);
  if (!fs.existsSync(botDir)) return [];
  try {
    var files = fs.readdirSync(botDir).filter(function(f) { return f.endsWith(".js"); });
    return files.map(function(f) {
      var ver = f.replace(/\.js$/, "");
      var stat = fs.statSync(path.join(botDir, f));
      var code = fs.readFileSync(path.join(botDir, f), "utf8");
      return { version: ver, date: stat.mtime.toISOString(), size: code.length };
    }).sort(function(a, b) { return b.version.localeCompare(a.version); });
  } catch (e) { return []; }
}

function getBotVersion(name, version) {
  var filePath = path.join(BOTS_VERSIONS_DIR, name, version + ".js");
  try {
    return fs.readFileSync(filePath, "utf8");
  } catch (e) { return null; }
}

function saveBot(name, code) {
  var currentCode = getBot(name);
  if (currentCode) {
    var botDir = path.join(BOTS_VERSIONS_DIR, name);
    if (!fs.existsSync(botDir)) fs.mkdirSync(botDir, { recursive: true });
    var ts = new Date().toISOString().replace(/[:.]/g, "-").replace("T", "_").slice(0, 19);
    fs.writeFileSync(path.join(botDir, ts + ".js"), currentCode);
  }
  var filePath = path.join(BOTS_DIR, name + ".js");
  fs.writeFileSync(filePath, code);
}

// ============ BOT ROTATION ============

function loadRotation() {
  try {
    return JSON.parse(fs.readFileSync(ROTATION_PATH, "utf-8"));
  } catch (e) {
    return { lastPlayed: [], sitOutQueue: [] };
  }
}

function saveRotation(state) {
  fs.writeFileSync(ROTATION_PATH, JSON.stringify(state, null, 2));
}

function selectBotsForGame(allBots) {
  if (allBots.length <= MAX_PLAYERS) return allBots.slice();

  var rotation = loadRotation();
  var allNames = allBots.map(function(b) { return b.name; });
  var nameSet = new Set(allNames);
  rotation.sitOutQueue = rotation.sitOutQueue.filter(function(n) { return nameSet.has(n); });

  var mustPlay = [];
  var remaining = [];
  for (var i = 0; i < allBots.length; i++) {
    if (rotation.sitOutQueue.indexOf(allBots[i].name) !== -1) {
      mustPlay.push(allBots[i]);
    } else {
      remaining.push(allBots[i]);
    }
  }

  var selected = [];
  if (mustPlay.length >= MAX_PLAYERS) {
    shuffle(mustPlay);
    selected = mustPlay.slice(0, MAX_PLAYERS);
  } else {
    selected = mustPlay.slice();
    shuffle(remaining);
    for (var i = 0; i < remaining.length && selected.length < MAX_PLAYERS; i++) {
      selected.push(remaining[i]);
    }
  }

  var selectedNames = new Set(selected.map(function(b) { return b.name; }));
  var satOut = allNames.filter(function(n) { return !selectedNames.has(n); });
  saveRotation({ lastPlayed: Array.from(selectedNames), sitOutQueue: satOut });

  return selected;
}

// ============ DEFAULT BOT ============

var DEFAULT_BOT_CODE = [
  'function decideAction(state) {',
  '  // Setup phases: place settlements and roads',
  '  if (state.phase.startsWith("setup_settlement")) {',
  '    if (state.legalPlacements.settlements.length > 0) {',
  '      var idx = Math.floor(Math.random() * state.legalPlacements.settlements.length);',
  '      return { action: "build_settlement", vertex: state.legalPlacements.settlements[idx] };',
  '    }',
  '  }',
  '  if (state.phase.startsWith("setup_road")) {',
  '    if (state.legalPlacements.roads.length > 0) {',
  '      var idx = Math.floor(Math.random() * state.legalPlacements.roads.length);',
  '      return { action: "build_road", edge: state.legalPlacements.roads[idx] };',
  '    }',
  '  }',
  '  // Main phase: robber first',
  '  if (state.phase === "move_robber") {',
  '    var hexes = state.board.hexes.filter(function(h, i) { return i !== state.robberHex && h.resource !== "desert"; });',
  '    if (hexes.length > 0) {',
  '      var pick = hexes[Math.floor(Math.random() * hexes.length)];',
  '      return { action: "move_robber", hex: pick.id };',
  '    }',
  '  }',
  '  // Try to build things',
  '  if (state.legalActions.indexOf("build_city") !== -1 && state.legalPlacements.cities.length > 0) {',
  '    var idx = Math.floor(Math.random() * state.legalPlacements.cities.length);',
  '    return { action: "build_city", vertex: state.legalPlacements.cities[idx] };',
  '  }',
  '  if (state.legalActions.indexOf("build_settlement") !== -1 && state.legalPlacements.settlements.length > 0) {',
  '    var idx = Math.floor(Math.random() * state.legalPlacements.settlements.length);',
  '    return { action: "build_settlement", vertex: state.legalPlacements.settlements[idx] };',
  '  }',
  '  if (state.legalActions.indexOf("build_road") !== -1 && state.legalPlacements.roads.length > 0) {',
  '    var idx = Math.floor(Math.random() * state.legalPlacements.roads.length);',
  '    return { action: "build_road", edge: state.legalPlacements.roads[idx] };',
  '  }',
  '  // Trade if we have 4+ of something and need something',
  '  if (state.legalActions.indexOf("trade_bank") !== -1) {',
  '    var res = state.myResources;',
  '    var types = ["wood","brick","sheep","wheat","ore"];',
  '    for (var i = 0; i < types.length; i++) {',
  '      if (res[types[i]] >= 4) {',
  '        for (var j = 0; j < types.length; j++) {',
  '          if (i !== j && res[types[j]] < 2) {',
  '            return { action: "trade_bank", give: types[i], receive: types[j] };',
  '          }',
  '        }',
  '      }',
  '    }',
  '  }',
  '  return { action: "end_turn" };',
  '}'
].join('\n');

// Ensure default bot exists
if (!fs.existsSync(path.join(BOTS_DIR, "random-bot.js"))) {
  fs.writeFileSync(path.join(BOTS_DIR, "random-bot.js"), DEFAULT_BOT_CODE);
}
if (!fs.existsSync(path.join(BOTS_DIR, "greedy-bot.js"))) {
  var greedyCode = [
    'function decideAction(state) {',
    '  if (state.phase.startsWith("setup_settlement")) {',
    '    // Pick settlement near high-value hexes',
    '    var best = -1, bestScore = -1;',
    '    for (var i = 0; i < state.legalPlacements.settlements.length; i++) {',
    '      var v = state.legalPlacements.settlements[i];',
    '      var vertex = state.board.vertices[v];',
    '      var score = 0;',
    '      for (var h = 0; h < vertex.hexes.length; h++) {',
    '        var hex = state.board.hexes[vertex.hexes[h]];',
    '        if (hex.resource !== "desert") {',
    '          score += (6 - Math.abs(7 - hex.number));',
    '        }',
    '      }',
    '      if (score > bestScore) { bestScore = score; best = v; }',
    '    }',
    '    if (best >= 0) return { action: "build_settlement", vertex: best };',
    '  }',
    '  if (state.phase.startsWith("setup_road")) {',
    '    if (state.legalPlacements.roads.length > 0) {',
    '      return { action: "build_road", edge: state.legalPlacements.roads[0] };',
    '    }',
    '  }',
    '  if (state.phase === "move_robber") {',
    '    // Put robber on opponent hex with highest number probability',
    '    var best = -1, bestScore = -1;',
    '    var hexes = state.board.hexes;',
    '    for (var i = 0; i < hexes.length; i++) {',
    '      if (i === state.robberHex || hexes[i].resource === "desert") continue;',
    '      var score = 6 - Math.abs(7 - hexes[i].number);',
    '      if (score > bestScore) { bestScore = score; best = i; }',
    '    }',
    '    if (best >= 0) return { action: "move_robber", hex: best };',
    '  }',
    '  // Prioritize: city > settlement > road',
    '  if (state.legalActions.indexOf("build_city") !== -1 && state.legalPlacements.cities.length > 0) {',
    '    return { action: "build_city", vertex: state.legalPlacements.cities[0] };',
    '  }',
    '  if (state.legalActions.indexOf("build_settlement") !== -1 && state.legalPlacements.settlements.length > 0) {',
    '    return { action: "build_settlement", vertex: state.legalPlacements.settlements[0] };',
    '  }',
    '  if (state.legalActions.indexOf("build_road") !== -1 && state.legalPlacements.roads.length > 0) {',
    '    return { action: "build_road", edge: state.legalPlacements.roads[0] };',
    '  }',
    '  if (state.legalActions.indexOf("trade_bank") !== -1) {',
    '    var res = state.myResources;',
    '    var types = ["wood","brick","sheep","wheat","ore"];',
    '    for (var i = 0; i < types.length; i++) {',
    '      if (res[types[i]] >= 4) {',
    '        for (var j = 0; j < types.length; j++) {',
    '          if (i !== j && res[types[j]] === 0) return { action: "trade_bank", give: types[i], receive: types[j] };',
    '        }',
    '      }',
    '    }',
    '  }',
    '  return { action: "end_turn" };',
    '}'
  ].join('\n');
  fs.writeFileSync(path.join(BOTS_DIR, "greedy-bot.js"), greedyCode);
}

// ============ BOT EXECUTION ============

function buildBotState(playerIndex) {
  var player = game.players[playerIndex];
  var isSetup = game.phase.startsWith("setup_");

  // Determine legal actions and placements
  var legalActions = [];
  var legalPlacements = { roads: [], settlements: [], cities: [] };
  var lastSettlement = player.settlements.length > 0 ? player.settlements[player.settlements.length - 1] : undefined;

  if (game.phase === "setup_settlement_1" || game.phase === "setup_settlement_2") {
    legalActions.push("build_settlement");
    legalPlacements.settlements = getLegalSettlements(playerIndex, true);
  } else if (game.phase === "setup_road_1" || game.phase === "setup_road_2") {
    legalActions.push("build_road");
    legalPlacements.roads = getLegalRoads(playerIndex, true, lastSettlement);
  } else if (game.phase === "move_robber") {
    legalActions.push("move_robber");
  } else if (game.phase === "main") {
    // Check what player can build
    if (canAfford(player, COSTS.road) && player.roads.length < 15) {
      var roads = getLegalRoads(playerIndex, false);
      if (roads.length > 0) {
        legalActions.push("build_road");
        legalPlacements.roads = roads;
      }
    }
    if (canAfford(player, COSTS.settlement) && player.settlements.length < 5) {
      var settlements = getLegalSettlements(playerIndex, false);
      if (settlements.length > 0) {
        legalActions.push("build_settlement");
        legalPlacements.settlements = settlements;
      }
    }
    if (canAfford(player, COSTS.city) && player.cities.length < 4) {
      var cities = getLegalCities(playerIndex);
      if (cities.length > 0) {
        legalActions.push("build_city");
        legalPlacements.cities = cities;
      }
    }
    // Bank trade: can trade 4 of one resource for 1 of another
    for (var r of RESOURCE_TYPES) {
      if (player.resources[r] >= 4) {
        legalActions.push("trade_bank");
        break;
      }
    }
    legalActions.push("end_turn");
  }

  // Build public player info (hide other players' exact resource counts in main game for fairness)
  var playerInfo = game.players.map(function(p, idx) {
    return {
      name: p.name,
      victoryPoints: p.victoryPoints,
      resources: idx === playerIndex ? Object.assign({}, p.resources) : { total: totalResources(p) },
      roads: p.roads.length,
      settlements: p.settlements.length,
      cities: p.cities.length,
      roadLength: p.roadLength,
      hasLongestRoad: p.hasLongestRoad,
      color: p.color
    };
  });

  // Serialize board (strip functions, just data)
  var boardData = {
    hexes: game.board.hexes.map(function(h) {
      return { id: h.id, q: h.q, r: h.r, resource: h.resource, number: h.number };
    }),
    vertices: game.board.vertices.map(function(v) {
      return { id: v.id, x: v.x, y: v.y, hexes: v.hexes, adjacentVertices: v.adjacentVertices, adjacentEdges: v.adjacentEdges };
    }),
    edges: game.board.edges.map(function(e) {
      return { id: e.id, vertices: e.vertices };
    }),
    vertexOwner: game.vertexOwner.map(function(o) {
      return o ? { player: o.player, type: o.type } : null;
    }),
    edgeOwner: game.edgeOwner.slice()
  };

  return {
    myIndex: playerIndex,
    turn: game.turn,
    phase: game.phase,
    board: boardData,
    players: playerInfo,
    diceRoll: game.diceRoll,
    robberHex: game.robberHex,
    myResources: Object.assign({}, player.resources),
    legalActions: legalActions,
    legalPlacements: legalPlacements
  };
}

function runBot(playerIndex) {
  var player = game.players[playerIndex];
  var state = buildBotState(playerIndex);
  var stateJSON = JSON.stringify(state);

  for (var attempt = 0; attempt < 3; attempt++) {
    try {
      var sandbox = {
        JSON: JSON,
        Math: Math,
        Array: Array,
        Object: Object,
        String: String,
        Number: Number,
        Boolean: Boolean,
        parseInt: parseInt,
        parseFloat: parseFloat,
        isNaN: isNaN,
        isFinite: isFinite,
        undefined: undefined,
        NaN: NaN,
        Infinity: Infinity
      };

      var wrappedCode = '"use strict";\n' +
        'var state = JSON.parse(__stateJSON__);\n' +
        '(function() {\n' +
        player.code + '\n' +
        '})();\n' +
        'var __result__ = decideAction(state);\n' +
        'JSON.stringify(__result__ || {});';

      sandbox.__stateJSON__ = stateJSON;
      var context = vm.createContext(sandbox);
      var resultStr = vm.runInNewContext(wrappedCode, context, { timeout: 1000 });
      return JSON.parse(resultStr);
    } catch (e) {
      console.log("Bot " + player.name + " error (attempt " + (attempt + 1) + "): " + e.message);
    }
  }
  // Default: end turn
  return { action: "end_turn" };
}

// ============ GAME LOGIC ============

function advanceSetup() {
  var numPlayers = game.players.length;

  if (game.phase === "setup_settlement_1") {
    game.phase = "setup_road_1";
    return;
  }
  if (game.phase === "setup_road_1") {
    // Move to next player or start round 2
    game.setupPlayerIndex += game.setupDirection;
    if (game.setupPlayerIndex >= numPlayers) {
      // Start round 2 in reverse
      game.setupDirection = -1;
      game.setupPlayerIndex = numPlayers - 1;
      game.phase = "setup_settlement_2";
    } else {
      game.phase = "setup_settlement_1";
    }
    return;
  }
  if (game.phase === "setup_settlement_2") {
    // Give resources for second settlement
    var pi = game.setupPlayerIndex;
    var lastSettlement = game.players[pi].settlements[game.players[pi].settlements.length - 1];
    var adjHexes = game.board.vertices[lastSettlement].hexes;
    for (var h = 0; h < adjHexes.length; h++) {
      var hex = game.board.hexes[adjHexes[h]];
      if (hex.resource !== "desert") {
        game.players[pi].resources[hex.resource]++;
      }
    }
    game.phase = "setup_road_2";
    return;
  }
  if (game.phase === "setup_road_2") {
    game.setupPlayerIndex += game.setupDirection;
    if (game.setupPlayerIndex < 0) {
      // Setup complete, start main game
      game.phase = "main";
      game.setupPlayerIndex = 0;
      return;
    }
    game.phase = "setup_settlement_2";
    return;
  }
}

function processSetupTick() {
  var pi = game.setupPlayerIndex;
  var action = runBot(pi);

  if (game.phase === "setup_settlement_1" || game.phase === "setup_settlement_2") {
    if (action.action === "build_settlement" && action.vertex !== undefined) {
      var legalSettlements = getLegalSettlements(pi, true);
      if (legalSettlements.indexOf(action.vertex) !== -1) {
        game.vertexOwner[action.vertex] = { player: pi, type: "settlement" };
        game.players[pi].settlements.push(action.vertex);
        recalcVP(pi);
        addLog(game.players[pi].name + " places settlement at V" + action.vertex);
        advanceSetup();
        return;
      }
    }
    // Invalid action: place randomly
    var legalSettlements = getLegalSettlements(pi, true);
    if (legalSettlements.length > 0) {
      var v = legalSettlements[Math.floor(Math.random() * legalSettlements.length)];
      game.vertexOwner[v] = { player: pi, type: "settlement" };
      game.players[pi].settlements.push(v);
      recalcVP(pi);
      addLog(game.players[pi].name + " places settlement at V" + v + " (auto)");
      advanceSetup();
    }
    return;
  }

  if (game.phase === "setup_road_1" || game.phase === "setup_road_2") {
    var lastSettlement = game.players[pi].settlements[game.players[pi].settlements.length - 1];
    if (action.action === "build_road" && action.edge !== undefined) {
      var legalRoads = getLegalRoads(pi, true, lastSettlement);
      if (legalRoads.indexOf(action.edge) !== -1) {
        game.edgeOwner[action.edge] = pi;
        game.players[pi].roads.push(action.edge);
        addLog(game.players[pi].name + " places road at E" + action.edge);
        advanceSetup();
        return;
      }
    }
    // Invalid action: place randomly
    var legalRoads = getLegalRoads(pi, true, lastSettlement);
    if (legalRoads.length > 0) {
      var e = legalRoads[Math.floor(Math.random() * legalRoads.length)];
      game.edgeOwner[e] = pi;
      game.players[pi].roads.push(e);
      addLog(game.players[pi].name + " places road at E" + e + " (auto)");
      advanceSetup();
    }
    return;
  }
}

function processMainTick() {
  var pi = game.turn % game.players.length;

  // Roll dice
  game.diceRoll = rollDice();
  addLog("Turn " + game.turn + ": " + game.players[pi].name + " rolls " + game.diceRoll);

  if (game.diceRoll === 7) {
    handleRobber(pi);
    // Bot must move robber
    game.phase = "move_robber";
    var action = runBot(pi);
    var newRobberHex;
    if (action.action === "move_robber" && action.hex !== undefined && action.hex !== game.robberHex && action.hex >= 0 && action.hex < game.board.hexes.length) {
      newRobberHex = action.hex;
      game.robberHex = action.hex;
      addLog(game.players[pi].name + " moves robber to hex " + action.hex);
    } else {
      // Random robber placement
      var candidates = [];
      for (var h = 0; h < game.board.hexes.length; h++) {
        if (h !== game.robberHex) candidates.push(h);
      }
      var pick = candidates[Math.floor(Math.random() * candidates.length)];
      newRobberHex = pick;
      game.robberHex = pick;
      addLog(game.players[pi].name + " moves robber to hex " + pick + " (auto)");
    }
    // Steal a random resource from an opponent adjacent to the robber's new hex
    stealFromAdjacentPlayer(pi, newRobberHex);
    game.phase = "main";
  } else {
    distributeResources(game.diceRoll);
  }

  // Bot takes actions (up to 10 actions per turn to prevent infinite loops)
  for (var actionCount = 0; actionCount < 10; actionCount++) {
    game.phase = "main";
    var action = runBot(pi);
    if (!action || action.action === "end_turn") break;

    if (action.action === "build_road" && action.edge !== undefined) {
      if (canAfford(game.players[pi], COSTS.road) && game.players[pi].roads.length < 15) {
        var legalRoads = getLegalRoads(pi, false);
        if (legalRoads.indexOf(action.edge) !== -1) {
          deductCost(game.players[pi], COSTS.road);
          game.edgeOwner[action.edge] = pi;
          game.players[pi].roads.push(action.edge);
          addLog(game.players[pi].name + " builds road at E" + action.edge);
          updateLongestRoad();
          continue;
        }
      }
    }

    if (action.action === "build_settlement" && action.vertex !== undefined) {
      if (canAfford(game.players[pi], COSTS.settlement) && game.players[pi].settlements.length < 5) {
        var legalSettlements = getLegalSettlements(pi, false);
        if (legalSettlements.indexOf(action.vertex) !== -1) {
          deductCost(game.players[pi], COSTS.settlement);
          game.vertexOwner[action.vertex] = { player: pi, type: "settlement" };
          game.players[pi].settlements.push(action.vertex);
          recalcVP(pi);
          addLog(game.players[pi].name + " builds settlement at V" + action.vertex);
          updateLongestRoad();
          // Check win
          if (game.players[pi].victoryPoints >= VP_TO_WIN) {
            endGame(pi, "victory_points");
            return;
          }
          continue;
        }
      }
    }

    if (action.action === "build_city" && action.vertex !== undefined) {
      if (canAfford(game.players[pi], COSTS.city) && game.players[pi].cities.length < 4) {
        if (canUpgradeToCity(action.vertex, pi)) {
          deductCost(game.players[pi], COSTS.city);
          game.vertexOwner[action.vertex].type = "city";
          // Move from settlements to cities
          var sIdx = game.players[pi].settlements.indexOf(action.vertex);
          if (sIdx !== -1) game.players[pi].settlements.splice(sIdx, 1);
          game.players[pi].cities.push(action.vertex);
          recalcVP(pi);
          addLog(game.players[pi].name + " upgrades to city at V" + action.vertex);
          // Check win
          if (game.players[pi].victoryPoints >= VP_TO_WIN) {
            endGame(pi, "victory_points");
            return;
          }
          continue;
        }
      }
    }

    if (action.action === "trade_bank" && action.give && action.receive) {
      if (RESOURCE_TYPES.indexOf(action.give) !== -1 && RESOURCE_TYPES.indexOf(action.receive) !== -1 && action.give !== action.receive) {
        if (game.players[pi].resources[action.give] >= 4) {
          game.players[pi].resources[action.give] -= 4;
          game.players[pi].resources[action.receive] += 1;
          addLog(game.players[pi].name + " trades 4 " + action.give + " for 1 " + action.receive);
          continue;
        }
      }
    }

    // Invalid action: skip
    break;
  }

  game.turn++;

  // Max turns safety: after 500 turns, highest VP wins
  if (game.turn >= 500) {
    var bestPlayer = 0;
    var bestVP = game.players[0].victoryPoints;
    for (var i = 1; i < game.players.length; i++) {
      if (game.players[i].victoryPoints > bestVP) {
        bestVP = game.players[i].victoryPoints;
        bestPlayer = i;
      }
    }
    endGame(bestPlayer, "max_turns");
  }
}

function processTick() {
  if (!game) return;

  if (game.phase.startsWith("setup_")) {
    processSetupTick();
  } else if (game.phase === "main" || game.phase === "move_robber") {
    processMainTick();
  }

  broadcastState();
}

function endGame(winnerIndex, reason) {
  game.phase = "finished";
  game.winner = winnerIndex;
  game.winReason = reason;

  var winnerName = game.players[winnerIndex].name;
  addLog(winnerName + " wins! (" + reason + ", " + game.players[winnerIndex].victoryPoints + " VP)");

  // Save to DB
  var playerNames = game.players.map(function(p) { return p.name; });
  try {
    db.prepare("INSERT INTO games (id, date, players, winner, reason, ticks) VALUES (?, ?, ?, ?, ?, ?)").run(
      game.id, new Date().toISOString(), JSON.stringify(playerNames), winnerName, reason, game.turn
    );
  } catch (e) {
    console.error("Failed to save game: " + e.message);
  }

  broadcastState();

  // Broadcast game over
  var msg = JSON.stringify({
    type: "game_over",
    winner: winnerName,
    reason: reason,
    ticks: game.turn,
    players: playerNames
  });
  wss.clients.forEach(function(ws) {
    if (ws.readyState === WebSocket.OPEN) ws.send(msg);
  });

  // Auto-start new game
  if (gameTimer) clearInterval(gameTimer);
  gameTimer = null;
  setTimeout(function() { startGame(); }, GAME_DELAY_MS);
}

function startGame() {
  if (gameTimer) { clearInterval(gameTimer); gameTimer = null; }
  game = createGame();
  if (!game) {
    setTimeout(function() { startGame(); }, 10000);
    return;
  }
  console.log("Starting game " + game.id + " with " + game.players.length + " players: " +
    game.players.map(function(p) { return p.name; }).join(", "));
  broadcastState();

  function scheduleNextTick() {
    gameTimer = setTimeout(function() {
      processTick();
      if (game && game.phase !== "finished") scheduleNextTick();
    }, TICK_MS);
  }
  scheduleNextTick();
}

// ============ WEBSOCKET ============

function serializeState() {
  if (!game) return JSON.stringify({ type: "state", game: null });

  var playerInfo = game.players.map(function(p) {
    return {
      name: p.name,
      color: p.color,
      victoryPoints: p.victoryPoints,
      resources: Object.assign({}, p.resources),
      roads: p.roads.slice(),
      settlements: p.settlements.slice(),
      cities: p.cities.slice(),
      roadLength: p.roadLength,
      hasLongestRoad: p.hasLongestRoad
    };
  });

  var hexData = game.board.hexes.map(function(h) {
    return { id: h.id, q: h.q, r: h.r, resource: h.resource, number: h.number };
  });

  var vertData = game.board.vertices.map(function(v) {
    return { id: v.id, x: v.x, y: v.y, hexes: v.hexes };
  });

  var edgeData = game.board.edges.map(function(e) {
    return { id: e.id, vertices: e.vertices };
  });

  return JSON.stringify({
    type: "state",
    game: {
      id: game.id,
      turn: game.turn,
      phase: game.phase,
      diceRoll: game.diceRoll,
      robberHex: game.robberHex,
      hexes: hexData,
      vertices: vertData,
      edges: edgeData,
      vertexOwner: game.vertexOwner,
      edgeOwner: game.edgeOwner,
      players: playerInfo,
      log: game.log.slice(-20),
      winner: game.winner,
      winReason: game.winReason,
      longestRoadPlayer: game.longestRoadPlayer,
      longestRoadLength: game.longestRoadLength
    }
  });
}

function broadcastState() {
  var msg = serializeState();
  wss.clients.forEach(function(ws) {
    if (ws.readyState === WebSocket.OPEN) ws.send(msg);
  });
}

server.on("upgrade", function(req, socket, head) {
  wss.handleUpgrade(req, socket, head, function(ws) {
    wss.emit("connection", ws, req);
  });
});

wss.on("connection", function(ws) {
  ws.send(serializeState());
});

// ============ API ROUTES ============

app.use(express.json({ limit: "1mb" }));
app.use(express.static(path.join(__dirname)));

app.get("/", function(req, res) {
  res.sendFile(path.join(__dirname, "index.html"));
});

app.get("/api/game/state", function(req, res) {
  if (!game) return res.json({ game: null });
  res.json(JSON.parse(serializeState()).game);
});

// Bot CRUD
app.get("/api/bots", function(req, res) {
  res.set("Cache-Control", "no-cache, no-store");
  var bots = listBots();
  res.json(bots.map(function(b) {
    return { name: b.name, updated: b.updated, size: b.size, versions: b.versions };
  }));
});

app.post("/api/bot/upload", function(req, res) {
  var name = req.body.name;
  var code = req.body.code;
  var password = req.body.password;

  if (password !== UPLOAD_PASSWORD) return res.status(403).json({ error: "Invalid password" });
  if (!name || !code) return res.status(400).json({ error: "name and code are required" });
  if (!/^[a-zA-Z0-9_-]+$/.test(name)) return res.status(400).json({ error: "Invalid bot name (alphanumeric, hyphens, underscores only)" });
  if (code.length > 200000) return res.status(400).json({ error: "Bot code too large (max 200KB)" });

  // Syntax check
  try {
    new Function(code);
  } catch (e) {
    return res.status(400).json({ error: "Syntax error: " + e.message });
  }

  saveBot(name, code);
  var versions = listBotVersions(name);
  broadcast({ type: "bot_updated", name: name, versions: versions.length });
  res.json({ ok: true, name: name, size: code.length });
});

app.get("/api/bot/:name", function(req, res) {
  var code = getBot(req.params.name);
  if (!code) return res.status(404).json({ error: "Bot not found" });
  res.json({ name: req.params.name, code: code });
});

app.get("/api/bot/:name/versions", function(req, res) {
  var versions = listBotVersions(req.params.name);
  res.json({ name: req.params.name, versions: versions });
});

app.get("/api/bot/:name/version/:ver", function(req, res) {
  var code = getBotVersion(req.params.name, req.params.ver);
  if (!code) return res.status(404).json({ error: "Version not found" });
  res.json({ name: req.params.name, version: req.params.ver, code: code });
});

app.post("/api/bot/:name/revert/:ver", function(req, res) {
  var password = req.body && req.body.password;
  if (password !== UPLOAD_PASSWORD) return res.status(403).json({ error: "Invalid password" });
  var code = getBotVersion(req.params.name, req.params.ver);
  if (!code) return res.status(404).json({ error: "Version not found" });
  saveBot(req.params.name, code);
  res.json({ ok: true, name: req.params.name, reverted_to: req.params.ver });
});

app.delete("/api/bot/:name", function(req, res) {
  var name = req.params.name;
  var password = req.body && req.body.password;
  if (password !== UPLOAD_PASSWORD) return res.status(403).json({ error: "Invalid password" });
  var botPath = path.join(BOTS_DIR, name + ".js");
  var versionsPath = path.join(BOTS_VERSIONS_DIR, name);
  if (!fs.existsSync(botPath)) return res.status(404).json({ error: "Bot not found" });
  try {
    fs.unlinkSync(botPath);
    if (fs.existsSync(versionsPath)) fs.rmSync(versionsPath, { recursive: true });
    broadcast({ type: "bot_updated", name: name, versions: 0 });
    res.json({ ok: true, deleted: name });
  } catch (e) {
    res.status(500).json({ error: "Failed to delete: " + e.message });
  }
});

// Leaderboard
app.get("/api/leaderboard", function(req, res) {
  var recent = parseInt(req.query.recent) || 0;
  var games;
  if (recent > 0) {
    games = db.prepare("SELECT * FROM games ORDER BY date DESC LIMIT ?").all(recent);
  } else {
    games = db.prepare("SELECT * FROM games ORDER BY date DESC").all();
  }
  var stats = {};
  for (var g of games) {
    var players = JSON.parse(g.players);
    for (var p of players) {
      if (!stats[p]) stats[p] = { name: p, wins: 0, games: 0 };
      stats[p].games++;
      if (g.winner === p) stats[p].wins++;
    }
  }
  var leaderboard = Object.values(stats).sort(function(a, b) {
    return b.wins - a.wins || a.games - b.games;
  });
  res.json(leaderboard);
});

app.get("/api/history", function(req, res) {
  var limit = parseInt(req.query.limit) || 10;
  var games = db.prepare("SELECT * FROM games ORDER BY date DESC LIMIT ?").all(limit);
  games.forEach(function(g) { g.players = JSON.parse(g.players); });
  res.json(games);
});

app.get("/api/stats/:name", function(req, res) {
  var name = req.params.name;
  var limit = parseInt(req.query.limit) || 50;
  var games = db.prepare("SELECT * FROM games ORDER BY date DESC LIMIT ?").all(limit);
  var botGames = [];
  var wins = 0, losses = 0;
  for (var g of games) {
    var players = JSON.parse(g.players);
    if (players.indexOf(name) === -1) continue;
    var won = g.winner === name;
    botGames.push({ date: g.date, winner: g.winner, reason: g.reason, ticks: g.ticks, won: won });
    if (won) wins++; else losses++;
  }
  res.json({
    name: name,
    games: botGames.length,
    wins: wins,
    losses: losses,
    winRate: botGames.length > 0 ? Math.round(wins / botGames.length * 100) : 0,
    recentGames: botGames.slice(0, 10)
  });
});

function broadcast(data) {
  var msg = JSON.stringify(data);
  wss.clients.forEach(function(ws) {
    if (ws.readyState === WebSocket.OPEN) ws.send(msg);
  });
}

// ============ START ============

server.listen(PORT, function() {
  console.log("Catan server running on port " + PORT);
  startGame();
});

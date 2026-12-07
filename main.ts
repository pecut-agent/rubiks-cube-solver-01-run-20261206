// Rubik's Cube solver: Herbert Kociemba's two-phase algorithm, implemented from
// scratch in this session (own code; the cube model — facelet order and the six
// face turns — is the competition's shared definition, as in the kit's
// generator/subject/cube.mjs). Three phase-1 axes (UD, FB, RL) are tried per cube
// and the shortest solution wins. All budgets are node counts, never the clock,
// so two executions write byte-identical outputs.
//
// Coordinates: corner twist (2187), edge flip (2048), UD-slice (495),
// corner permutation (40320), UD-edge permutation (40320), slice-edge
// permutation (24). Phase 1 drives (twist, flip, slice) to zero (the G1
// subgroup); phase 2 solves (corner perm, edge perm, slice perm) inside G1.
// Pruning tables are exact BFS distances over coordinate pairs, built at
// startup. The search is an exhaustive IDA* over phase-1 sequences (depth
// <= 12) with, per G1 state reached, an exact shortest phase-2 search.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
// The six face turns as cubie permutations (the cube definition shared with
// the kit's generator and checker).
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const OPP = [3, 4, 5, 0, 1, 2];
// Phase-2 moves: U, U2, U', D, D2, D', R2, L2, F2, B2
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
// Node budget per cube per axis (deterministic; the whole set stays well
// inside the 60 s wall on the practice set).
const NODES_PER_AXIS = 8000000;

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push([]);
  for (let k = 0; k <= 4; k++) {
    if (k > n || k < 0) { CNK[n].push(0); continue; }
    let r = 1;
    for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
    CNK[n].push(r);
  }
}

// ---------- facelet string <-> cubie state (Kociemba order U,R,F,D,L,B) ----------
const f = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [f('U', 9), f('R', 1), f('F', 3)], [f('U', 7), f('F', 1), f('L', 3)],
  [f('U', 1), f('L', 1), f('B', 3)], [f('U', 3), f('B', 1), f('R', 3)],
  [f('D', 3), f('F', 9), f('R', 7)], [f('D', 1), f('L', 9), f('F', 7)],
  [f('D', 7), f('B', 9), f('L', 7)], [f('D', 9), f('R', 9), f('B', 7)],
];
const EDGE_FACELET = [
  [f('U', 6), f('R', 2)], [f('U', 8), f('F', 2)], [f('U', 4), f('L', 2)], [f('U', 2), f('B', 2)],
  [f('D', 6), f('R', 8)], [f('D', 2), f('F', 8)], [f('D', 4), f('L', 8)], [f('D', 8), f('B', 8)],
  [f('F', 6), f('R', 4)], [f('F', 4), f('L', 6)], [f('B', 6), f('L', 4)], [f('B', 4), f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function cubeFromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}

// ---------- coordinate encode / decode ----------
// twist: co[0..6] base-3 (co[7] follows from the sum); 0 = solved.
function twistOf(co) { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + co[i]; return t; }
function coFromTwist(t) {
  const co = new Array(8).fill(0);
  let s = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
  return co;
}
// flip: eo[0..10] base-2; 0 = solved.
function flipOf(eo) { let fl = 0; for (let i = 10; i >= 0; i--) fl = fl * 2 + eo[i]; return fl; }
function eoFromFlip(fl) {
  const eo = new Array(12).fill(0);
  let s = 0;
  for (let i = 0; i < 11; i++) { eo[i] = fl & 1; s += eo[i]; fl >>= 1; }
  eo[11] = s % 2;
  return eo;
}
// slice: the 4 slots holding UD-slice edges (pieces 8..11), ranked
// combinatorially; 0 = solved (slice edges in slots 8..11).
function sliceOf(ep) {
  const s = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) s.push(i);
  return 494 - (CNK[s[0]][1] + CNK[s[1]][2] + CNK[s[2]][3] + CNK[s[3]][4]);
}
function slotsFromRank(rank) {
  const s = [0, 0, 0, 0];
  let rem = rank;
  for (let j = 3; j >= 0; j--) {
    const cap = j === 3 ? 11 : s[j + 1] - 1;
    let n = j;
    while (n < cap && CNK[n + 1][j + 1] <= rem) n++;
    s[j] = n;
    rem -= CNK[n][j + 1];
  }
  return s;
}
// corner permutation: Lehmer code of cp; 0 = solved.
function cornPermOf(cp) {
  let idx = 0;
  for (let i = 0; i < 8; i++) {
    let c = 0;
    for (let j = i + 1; j < 8; j++) if (cp[j] < cp[i]) c++;
    idx += c * FACT[7 - i];
  }
  return idx;
}
function cpFromPerm(idx) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  const cp = new Array(8);
  for (let i = 0; i < 8; i++) {
    const fac = FACT[7 - i];
    const c = (idx / fac) | 0;
    idx -= c * fac;
    cp[i] = avail.splice(c, 1)[0];
  }
  return cp;
}
// UD-edge permutation (G1 only): Lehmer code of ep[0..7]; 0 = solved.
function edgePermOf(ep) {
  let idx = 0;
  for (let i = 0; i < 8; i++) {
    let c = 0;
    for (let j = i + 1; j < 8; j++) if (ep[j] < ep[i]) c++;
    idx += c * FACT[7 - i];
  }
  return idx;
}
// slice-edge permutation (G1 only): Lehmer code of ep[8..11] - 8; 0 = solved.
function slicePermOf(ep) {
  let idx = 0;
  for (let i = 0; i < 4; i++) {
    let c = 0;
    for (let j = i + 1; j < 4; j++) if (ep[8 + j] < ep[8 + i]) c++;
    idx += c * FACT[3 - i];
  }
  return idx;
}

// ---------- cubie helpers ----------
function identCubie() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function applyFace(c, f) {
  const m = BASIC[f];
  const ncp = new Array(8), nco = new Array(8);
  for (let i = 0; i < 8; i++) { ncp[i] = c.cp[m.cp[i]]; nco[i] = (c.co[m.cp[i]] + m.co[i]) % 3; }
  const nep = new Array(12), neo = new Array(12);
  for (let i = 0; i < 12; i++) { nep[i] = c.ep[m.ep[i]]; neo[i] = (c.eo[m.ep[i]] + m.eo[i]) % 2; }
  c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
}
function applyMove(c, m) {
  const f = (m / 3) | 0;
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) applyFace(c, f);
}

// ---------- move tables ----------
// Six base-face tables per coordinate, composed to the 18 moves.
function buildMoveTable(size, make, read) {
  const base = new Uint16Array(6 * size);
  for (let f = 0; f < 6; f++) {
    for (let v = 0; v < size; v++) {
      const c = make(v);
      applyFace(c, f);
      base[f * size + v] = read(c);
    }
  }
  const tab = new Uint16Array(18 * size);
  for (let f = 0; f < 6; f++) {
    for (let v = 0; v < size; v++) tab[(f * 3) * size + v] = base[f * size + v];
    for (let v = 0; v < size; v++) tab[(f * 3 + 1) * size + v] = base[f * size + base[f * size + v]];
    for (let v = 0; v < size; v++) tab[(f * 3 + 2) * size + v] = base[f * size + tab[(f * 3 + 1) * size + v]];
  }
  return tab;
}

let TABLES = null;
function initTables() {
  if (TABLES) return TABLES;
  const twistMove = buildMoveTable(2187, (v) => { const c = identCubie(); c.co = coFromTwist(v); return c; }, (c) => twistOf(c.co));
  const flipMove = buildMoveTable(2048, (v) => { const c = identCubie(); c.eo = eoFromFlip(v); return c; }, (c) => flipOf(c.eo));
  const sliceMove = buildMoveTable(495, (v) => {
    const c = identCubie();
    const slots = slotsFromRank(494 - v);
    let si = 0, ui = 0;
    for (let i = 0; i < 12; i++) {
      if (slots.includes(i)) c.ep[i] = 8 + si++;
      else c.ep[i] = ui++;
    }
    return c;
  }, (c) => sliceOf(c.ep));
  const cornPermMove = buildMoveTable(40320, (v) => { const c = identCubie(); c.cp = cpFromPerm(v); return c; }, (c) => cornPermOf(c.cp));
  // Edge/slice permutation tables: only the 10 phase-2 moves keep a G1 state
  // in G1, so only those are defined here.
  const edgePermMove = new Uint16Array(18 * 40320);
  const slicePermMove = new Uint16Array(18 * 24);
  for (const m of P2) {
    const f = (m / 3) | 0, times = (m % 3) + 1;
    for (let v = 0; v < 40320; v++) {
      const c = identCubie();
      const ud = cpFromPerm(v);
      for (let i = 0; i < 8; i++) c.ep[i] = ud[i];
      for (let k = 0; k < times; k++) applyFace(c, f);
      edgePermMove[m * 40320 + v] = edgePermOf(c.ep);
    }
    for (let v = 0; v < 24; v++) {
      const c = identCubie();
      const avail = [8, 9, 10, 11];
      let rem = v;
      for (let i = 0; i < 4; i++) {
        const fac = FACT[3 - i];
        const ci = (rem / fac) | 0;
        rem -= ci * fac;
        c.ep[8 + i] = avail.splice(ci, 1)[0];
      }
      for (let k = 0; k < times; k++) applyFace(c, f);
      slicePermMove[m * 24 + v] = slicePermOf(c.ep);
    }
  }
  TABLES = { twistMove, flipMove, sliceMove, cornPermMove, edgePermMove, slicePermMove };
  return TABLES;
}

// ---------- pruning tables (exact BFS distances over coordinate pairs) ----------
function bfsPair(sizeA, sizeB, moveA, moveB, moves) {
  const N = sizeA * sizeB;
  const dist = new Int8Array(N).fill(-1);
  const q = new Int32Array(N);
  let qh = 0, qt = 0;
  dist[0] = 0; q[qt++] = 0;
  while (qh < qt) {
    const s = q[qh++];
    const a = (s / sizeB) | 0, b = s % sizeB;
    const d = dist[s] + 1;
    for (let k = 0; k < moves.length; k++) {
      const m = moves[k];
      const ns = moveA[m * sizeA + a] * sizeB + moveB[m * sizeB + b];
      if (dist[ns] === -1) { dist[ns] = d; q[qt++] = ns; }
    }
  }
  return dist;
}

let PRUNE = null;
function initPrune() {
  if (PRUNE) return PRUNE;
  const T = initTables();
  const all18 = Array.from({ length: 18 }, (_, i) => i);
  const prST = bfsPair(495, 2187, T.sliceMove, T.twistMove, all18);
  const prFS = bfsPair(2048, 495, T.flipMove, T.sliceMove, all18);
  const prCP = bfsPair(40320, 24, T.cornPermMove, T.slicePermMove, P2);
  const prEP = bfsPair(40320, 24, T.edgePermMove, T.slicePermMove, P2);
  PRUNE = { prST, prFS, prCP, prEP };
  return PRUNE;
}

// ---------- whole-cube rotations (multi-axis search) ----------
// A rotation rho permutes facelet slots and face names; renaming a cube by
// rho, s_new[rho.slot[p]] = rho.faceMap[s[p]], is a cube-group automorphism
// that fixes the solved state. Solving the renamed cube and mapping each
// move's face back by rho.faceMap^-1 solves the original. 3D sticker coords
// (position + face normal) identify each sticker; verified against the kit's
// corner/edge facelet tables.
function _pos3d(face, r, c) {
  switch (face) {
    case 0: return [c - 1, 1, r - 1];
    case 1: return [1, 1 - r, 1 - c];
    case 2: return [c - 1, 1 - r, 1];
    case 3: return [c - 1, -1, 1 - r];
    case 4: return [-1, 1 - r, c - 1];
    case 5: return [1 - c, 1 - r, -1];
  }
}
const _NORM = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const _P3 = [];
for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) _P3.push([..._pos3d(f, r, c), ..._NORM[f]]);
const _idxOf = new Map(_P3.map((p, i) => [p.join(','), i]));
function _makeRho(fn, faceMap) {
  const slot = new Array(54);
  for (let p = 0; p < 54; p++) {
    const [x, y, z, nx, ny, nz] = _P3[p];
    slot[p] = _idxOf.get([...fn(x, y, z), ...fn(nx, ny, nz)].join(','));
  }
  return { slot, faceMap };
}
// axis 1: (x,y,z)->(x,z,-y), U->B, B->D, D->F, F->U (phase-1 axis becomes F/B)
// axis 2: (x,y,z)->(y,-x,z), U->R, R->D, D->L, L->U (phase-1 axis becomes R/L)
const RHO = [
  null,
  _makeRho((x, y, z) => [x, z, -y], { U: 'B', B: 'D', D: 'F', F: 'U', R: 'R', L: 'L' }),
  _makeRho((x, y, z) => [y, -x, z], { U: 'R', R: 'D', D: 'L', L: 'U', F: 'F', B: 'B' }),
];
function renameFacelets(s, axis) {
  if (axis === 0) return s;
  const rho = RHO[axis];
  const out = new Array(54);
  for (let p = 0; p < 54; p++) out[rho.slot[p]] = rho.faceMap[s[p]];
  return out.join('');
}
function mapMoveBack(m, axis) {
  if (axis === 0) return m;
  const fm = RHO[axis].faceMap;
  const inv = {};
  for (const k of Object.keys(fm)) inv[fm[k]] = k;
  const f = FACES[(m / 3) | 0];
  return FACES.indexOf(inv[f]) * 3 + (m % 3);
}

// ---------- search (per-cube state) ----------
const S = {
  nodes: 0, budget: 0, aborted: false,
  bestLen: 99, bestSeq: null,
  g1cache: new Map(),
  seq1: new Int8Array(13),
  seq2: new Int8Array(19),
  found2: -1,
  orig: null,
  maxD1: 12,
};

function replaySeq1(depth) {
  const c = { cp: S.orig.cp.slice(), co: S.orig.co.slice(), ep: S.orig.ep.slice(), eo: S.orig.eo.slice() };
  for (let i = 0; i < depth; i++) applyMove(c, S.seq1[i]);
  return { cp: cornPermOf(c.cp), ep: edgePermOf(c.ep), sp: slicePermOf(c.ep) };
}

function dfs2(cpI, epI, spI, depth, maxD, lastFace, lastMove) {
  const T = TABLES, P = PRUNE;
  S.nodes++;
  if (S.nodes > S.budget) { S.aborted = true; return false; }
  const hCP = P.prCP[cpI * 24 + spI];
  const hEP = P.prEP[epI * 24 + spI];
  const h = hCP > hEP ? hCP : hEP;
  if (h === 0) { S.found2 = depth; return true; }
  if (depth + h > maxD) return false;
  for (let k = 0; k < P2.length; k++) {
    const m = P2[k];
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (lastFace >= 0 && f === OPP[lastFace] && m < lastMove) continue;
    S.seq2[depth] = m;
    if (dfs2(T.cornPermMove[m * 40320 + cpI], T.edgePermMove[m * 40320 + epI], T.slicePermMove[m * 24 + spI], depth + 1, maxD, f, m)) return true;
    if (S.aborted) return false;
  }
  return false;
}

function searchPhase2(cpI, epI, spI, limit) {
  const P = PRUNE;
  const h = Math.max(P.prCP[cpI * 24 + spI], P.prEP[epI * 24 + spI]);
  for (let L = h; L <= limit; L++) {
    S.found2 = -1;
    if (dfs2(cpI, epI, spI, 0, L, -1, -1)) return Array.from(S.seq2.slice(0, S.found2));
    if (S.aborted) return null;
  }
  return null;
}

function atG1(depth) {
  const { cp, ep, sp } = replaySeq1(depth);
  const key = cp * 967680 + ep * 24 + sp;
  const cached = S.g1cache.get(key);
  if (cached && cached.l2 !== Infinity) {
    const total = depth + cached.l2;
    if (total < S.bestLen) {
      S.bestLen = total;
      S.bestSeq = Array.from(S.seq1.slice(0, depth)).concat(cached.seq2);
    }
    return;
  }
  if (cached && cached.l2 === Infinity) {
    if (depth + cached.lim + 1 >= S.bestLen) return;
  }
  const limit = S.bestLen - 1 - depth;
  if (limit < 0) return;
  const seq2 = searchPhase2(cp, ep, sp, limit);
  if (seq2 === null) {
    if (!cached) S.g1cache.set(key, { l1: depth, l2: Infinity, lim: limit, seq2: null });
    else if (limit > cached.lim) cached.lim = limit;
    return;
  }
  S.g1cache.set(key, { l1: depth, l2: seq2.length, lim: limit, seq2 });
  const total = depth + seq2.length;
  if (total < S.bestLen) {
    S.bestLen = total;
    S.bestSeq = Array.from(S.seq1.slice(0, depth)).concat(seq2);
  }
}

function dfs1(tw, fl, sl, depth, lastFace, lastMove) {
  const T = TABLES, P = PRUNE;
  S.nodes++;
  if (S.nodes > S.budget) { S.aborted = true; return; }
  const hST = P.prST[sl * 2187 + tw];
  const hFS = P.prFS[fl * 495 + sl];
  const h = hST > hFS ? hST : hFS;
  if (h === 0) { atG1(depth); return; }
  if (depth + h > S.maxD1) return;
  if (depth + h >= S.bestLen) return;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (lastFace >= 0 && f === OPP[lastFace] && m < lastMove) continue;
    S.seq1[depth] = m;
    dfs1(T.twistMove[m * 2187 + tw], T.flipMove[m * 2048 + fl], T.sliceMove[m * 495 + sl], depth + 1, f, m);
    if (S.aborted) return;
  }
}

function solveOneAxis(facelets, budget, initBest) {
  initTables();
  initPrune();
  const cube = cubeFromFacelets(facelets);
  if (!cube) return null;
  S.nodes = 0;
  S.budget = budget;
  S.aborted = false;
  S.bestLen = initBest + 1;
  S.bestSeq = null;
  S.g1cache = new Map();
  S.maxD1 = 12;
  S.orig = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
  dfs1(twistOf(cube.co), flipOf(cube.eo), sliceOf(cube.ep), 0, -1, -1);
  return S.bestSeq;
}

function solveCube(facelets) {
  let best = null;
  // Axis 0 first (usually the cheapest to prove); then the other two axes.
  // An axis is skipped once the best is already at par-level or better is
  // impossible to beat within the remaining budget (handled by bestLen).
  for (let axis = 0; axis < 3; axis++) {
    const rel = renameFacelets(facelets, axis);
    const initBest = best ? best.length - 1 : 22;
    const seq = solveOneAxis(rel, NODES_PER_AXIS, initBest);
    if (seq && (!best || seq.length < best.length)) {
      best = seq.map((m) => mapMoveBack(m, axis));
    }
    if (best && best.length <= 14) break; // cannot do much better than par
  }
  if (!best) {
    // Fallback: a plain first-solution search with a generous budget.
    const seq = solveOneAxis(facelets, NODES_PER_AXIS * 4, 22);
    if (seq) best = seq;
  }
  return best;
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------- main ----------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const moves = solveCube(facelets);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
}

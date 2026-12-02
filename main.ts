// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Two engines, both written from scratch for this competition:
//   1. A constraint solver: exact DP line solver (prefix/suffix feasibility
//      over the block clues) + dirty-line propagation + single-cell probing
//      + deterministic DFS. Solves the small and mid-size puzzles.
//   2. A CDCL SAT solver (watched literals, VSIDS, 1-UIP learning, LBD-based
//      clause management, Glucose-style restarts) over an automaton encoding
//      of every line: S[i][s] = "after i cells the block automaton is in
//      state s", with transition clauses in both directions, so unit
//      propagation enforces the same filtering as the DP line solver while
//      clause learning prunes across lines. Cell variables are the primary
//      branching variables (their VSIDS bumps are weighted) and are branched
//      filled-first, matching the ~0.51 fill density of the drawn puzzles.
//      This engine cracks large puzzles the first one cannot.
//
// All work is budgeted by deterministic counters (line solves, conflicts),
// never by wall time, so two runs produce byte-identical output. Puzzles
// neither engine solves fall back to their propagated partial grid, so
// every instance always gets a well-formed solution.txt.
//
// Input:  /input/<id>/puzzle.txt ("<width> <height>", one clue line per
//   row, then one per column; an empty clue is "0").
// Output: /output/<id>/solution.txt, one line per row of '#' / '.'.
// Runs as: node /bot/main.ts (Node 22; plain JavaScript in a .ts file).

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

// ------------------------------------------------------------- puzzle ---

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function verifyAll(grid, W, H, rows, cols) {
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  const lineClue = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) { out.push(run); run = 0; }
    }
    if (run > 0) out.push(run);
    return out;
  };
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  }
  const col = new Int8Array(H);
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!same(lineClue(col), cols[x])) return false;
  }
  return true;
}

function render(grid, W, H) {
  const out = [];
  for (let y = 0; y < H; y++) {
    let row = '';
    for (let x = 0; x < W; x++) row += grid[y * W + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ------------------------------------------- engine 1: line DP + search ---

// Deterministic work budget for engine 1, counted in line solves.
const WORK_PER_PUZZLE = 400000;
const WORK_TOTAL = 1600000;
let workLeft = WORK_TOTAL;
let outOfWork = false;

const MAXL = 128;
const prefBuf = new Uint8Array((MAXL + 1) * (MAXL + 1));
const suffBuf = new Uint8Array((MAXL + 1) * (MAXL + 1));
const zeroPrefBuf = new Int32Array(MAXL + 1);
const canEmptyBuf = new Uint8Array(MAXL);
const fillMarkBuf = new Int32Array(MAXL + 1);

// Solve one line exactly. `known` is an Int8Array of UNKNOWN / EMPTY /
// FILLED, `blocks` the clue's block lengths. Writes the forced value of
// each cell into `out` (UNKNOWN where not forced). False on contradiction.
function solveLine(known, blocks, out) {
  if (outOfWork) return false;
  workLeft--;
  if (workLeft < 0) { outOfWork = true; return false; }
  const n = known.length;
  const m = blocks.length;
  const S = MAXL + 1;
  for (let i = 0; i < n; i++) zeroPrefBuf[i + 1] = zeroPrefBuf[i] + (known[i] === EMPTY ? 1 : 0);
  const blockOk = (s, len) => zeroPrefBuf[s + len] - zeroPrefBuf[s] === 0;

  for (let i = 0; i <= n; i++) prefBuf[i] = known[i - 1] !== FILLED && (i === 0 || prefBuf[i - 1] === 1) ? 1 : 0;
  for (let j = 1; j <= m; j++) {
    const b = blocks[j - 1];
    const row = j * S;
    const prev = (j - 1) * S;
    prefBuf[row] = 0;
    for (let i = 1; i <= n; i++) {
      let ok = 0;
      if (prefBuf[row + i - 1] && known[i - 1] !== FILLED) ok = 1;
      if (!ok) {
        const s = i - b;
        if (s >= 0 && blockOk(s, b)) {
          if (s === 0) {
            if (j === 1) ok = 1;
          } else if (prefBuf[prev + s - 1] && known[s - 1] !== FILLED) {
            ok = 1;
          }
        }
      }
      prefBuf[row + i] = ok;
    }
  }
  if (!prefBuf[m * S + n]) return false;

  for (let i = 0; i <= n; i++) suffBuf[m * S + i] = 1;
  for (let i = n - 1; i >= 0; i--) suffBuf[m * S + i] = suffBuf[m * S + i + 1] && known[i] !== FILLED ? 1 : 0;
  for (let j = m - 1; j >= 0; j--) {
    const b = blocks[j];
    const row = j * S;
    const next = (j + 1) * S;
    suffBuf[row + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let ok = 0;
      if (suffBuf[row + i + 1] && known[i] !== FILLED) ok = 1;
      if (!ok) {
        const e = i + b;
        if (e <= n && blockOk(i, b)) {
          if (e === n) {
            if (j === m - 1) ok = 1;
          } else if (known[e] !== FILLED && suffBuf[next + e + 1]) {
            ok = 1;
          }
        }
      }
      suffBuf[row + i] = ok;
    }
  }

  for (let c = 0; c < n; c++) canEmptyBuf[c] = 0;
  for (let c = 0; c < n; c++) {
    if (known[c] === FILLED) continue;
    for (let j = 0; j <= m; j++) {
      if (prefBuf[j * S + c] && suffBuf[j * S + c + 1]) { canEmptyBuf[c] = 1; break; }
    }
  }
  for (let c = 0; c <= n; c++) fillMarkBuf[c] = 0;
  for (let j = 0; j < m; j++) {
    const b = blocks[j];
    for (let s = 0; s + b <= n; s++) {
      if (!blockOk(s, b)) continue;
      const left = j === 0 ? prefBuf[s] === 1 : s >= 1 && known[s - 1] !== FILLED && prefBuf[j * S + s - 1] === 1;
      if (!left) continue;
      const e = s + b;
      const right = j === m - 1 ? suffBuf[m * S + e] === 1 : e < n && known[e] !== FILLED && suffBuf[(j + 1) * S + e + 1] === 1;
      if (!right) continue;
      fillMarkBuf[s]++;
      fillMarkBuf[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < n; c++) {
    run += fillMarkBuf[c];
    const f = run > 0;
    const e = canEmptyBuf[c] === 1;
    if (!f && !e) return false;
    if (known[c] !== UNKNOWN) { out[c] = known[c]; continue; }
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// Propagate line solving to a fixed point. Mutates grid in place.
// Returns 'solved', 'stuck', or 'contradiction'.
function propagate(grid, W, H, rows, cols, rowDirty, colDirty) {
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (!solveLine(rowBuf, rows[y], rowOut)) return outOfWork ? 'stuck' : 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (!solveLine(colBuf, cols[x], colOut)) return outOfWork ? 'stuck' : 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < W * H; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verifyAll(grid, W, H, rows, cols) ? 'solved' : 'contradiction';
}

function trial(puzzle, grid, cell, value) {
  const { width: W, height: H, rows, cols } = puzzle;
  const g = grid.slice();
  g[cell] = value;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const status = propagate(g, W, H, rows, cols, dr, dc);
  return { grid: g, status };
}

// Line solving, then probing: each unknown cell tried both ways; a value
// that contradicts is ruled out, the cells both trials agree on are set.
function probe(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const N = W * H;
  let status = propagate(grid, W, H, rows, cols, new Uint8Array(H).fill(1), new Uint8Array(W).fill(1));
  if (status !== 'stuck' || outOfWork) return status;
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < N; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      const a = trial(puzzle, grid, cell, FILLED);
      if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
      if (outOfWork) return 'stuck';
      const b = trial(puzzle, grid, cell, EMPTY);
      if (outOfWork) return 'stuck';
      if (b.status === 'solved' && a.status === 'contradiction') { grid.set(b.grid); return 'solved'; }
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        for (let i = 0; i < N; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) {
          status = propagate(grid, W, H, rows, cols, new Uint8Array(H).fill(1), new Uint8Array(W).fill(1));
          if (status !== 'stuck') return status;
        }
      }
      if (changed) moved = true;
    }
  }
  return 'stuck';
}

function branchCell(grid, W, H) {
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  return best;
}

function dfs(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  const status = probe(puzzle, grid);
  if (status === 'solved') return grid;
  if (status !== 'stuck' || outOfWork) return null;
  const cell = branchCell(grid, W, H);
  if (cell < 0) return null;
  for (const v of [FILLED, EMPTY]) {
    const g = grid.slice();
    g[cell] = v;
    const r = dfs(puzzle, g);
    if (r) return r;
    if (outOfWork) return null;
  }
  return null;
}

// Engine 1: returns a verified solved grid, or null.
function tryClassic(puzzle) {
  const { width: W, height: H } = puzzle;
  workLeft = Math.min(workLeft, WORK_PER_PUZZLE);
  outOfWork = false;
  const grid = new Int8Array(W * H).fill(UNKNOWN);
  const solved = dfs(puzzle, grid);
  return solved && verifyAll(solved, W, H, puzzle.rows, puzzle.cols) ? solved : null;
}

// Best-effort partial grid: every forced cell respected, the rest empty.
function fallbackGrid(puzzle) {
  const { width: W, height: H, rows, cols } = puzzle;
  workLeft = Math.max(workLeft, 20000);
  outOfWork = false;
  const g = new Int8Array(W * H).fill(UNKNOWN);
  propagate(g, W, H, rows, cols, new Uint8Array(H).fill(1), new Uint8Array(W).fill(1));
  for (let i = 0; i < W * H; i++) if (g[i] === UNKNOWN) g[i] = EMPTY;
  return g;
}

// ------------------------------------------- engine 2: CDCL SAT solver ---
//
// Literal encoding: var v >= 1; lit = 2*v (x_v) or 2*v+1 (not x_v);
// negation is lit^1. Clauses live in one flat literal pool; watcher lists
// hold flat [clauseId, blockerLit] pairs.

class SatSolver {
  constructor() {
    this.nVars = 0;
    this.assigns = [0];
    this.level = [0];
    this.reason = [-1];
    this.activity = [0];
    this.polarity = [false];
    this.trail = [];
    this.trailLim = [];
    this.qhead = 0;
    this.pool = [];
    this.cOff = [];
    this.cLen = [];
    this.cLearnt = [];
    this.cAct = [];
    this.cLBD = [];
    this.cDeleted = [];
    this.watchers = null;
    this.varInc = 1;
    this.claInc = 1;
    this.conflicts = 0;
    this.ok = true;
    this.heap = [];
    this.heapPos = [-1];
    this.nLearntAlive = 0;
    this.isPrimary = [false];
  }

  newVar() {
    const v = ++this.nVars;
    this.assigns.push(0);
    this.level.push(0);
    this.reason.push(-1);
    this.activity.push(0);
    this.polarity.push(false);
    this.heapPos.push(-1);
    this.isPrimary.push(false);
    return v;
  }

  // Primary variables (the puzzle cells) dominate branching: they start
  // with activity 1 and their VSIDS bumps are weighted x1024.
  markPrimary(v) { this.isPrimary[v] = true; this.activity[v] = 1; }

  litVal(l) {
    const a = this.assigns[l >> 1];
    if (a === 0) return 0;
    return (l & 1) === 0 ? a : -a;
  }

  enqueue(l, reason) {
    const v = l >> 1;
    const val = (l & 1) === 0 ? 1 : -1;
    if (this.assigns[v] !== 0) return this.assigns[v] === val;
    this.assigns[v] = val;
    this.level[v] = this.trailLim.length;
    this.reason[v] = reason;
    this.trail.push(l);
    return true;
  }

  cancelUntil(lvl) {
    if (this.trailLim.length <= lvl) return;
    const target = this.trailLim[lvl];
    for (let i = this.trail.length - 1; i >= target; i--) {
      const v = this.trail[i] >> 1;
      this.polarity[v] = this.assigns[v] === 1;
      this.assigns[v] = 0;
      this.reason[v] = -1;
      this.level[v] = 0;
      this.heapInsert(v);
    }
    this.trail.length = target;
    this.trailLim.length = lvl;
    this.qhead = target;
  }

  heapCmp(a, b) { return this.activity[a] > this.activity[b]; }
  heapSiftUp(i) {
    const v = this.heap[i];
    while (i > 0) {
      const parent = (i - 1) >> 1;
      if (!this.heapCmp(v, this.heap[parent])) break;
      this.heap[i] = this.heap[parent];
      this.heapPos[this.heap[i]] = i;
      i = parent;
    }
    this.heap[i] = v; this.heapPos[v] = i;
  }
  heapSiftDown(i) {
    const v = this.heap[i];
    const n = this.heap.length;
    for (;;) {
      let child = 2 * i + 1;
      if (child >= n) break;
      if (child + 1 < n && this.heapCmp(this.heap[child + 1], this.heap[child])) child++;
      if (!this.heapCmp(this.heap[child], v)) break;
      this.heap[i] = this.heap[child];
      this.heapPos[this.heap[i]] = i;
      i = child;
    }
    this.heap[i] = v; this.heapPos[v] = i;
  }
  heapInsert(v) {
    if (this.heapPos[v] !== -1) return;
    this.heapPos[v] = this.heap.length;
    this.heap.push(v);
    this.heapSiftUp(this.heapPos[v]);
  }
  heapRemoveMax() {
    const top = this.heap[0];
    const last = this.heap.pop();
    this.heapPos[top] = -1;
    if (this.heap.length > 0) {
      this.heap[0] = last;
      this.heapPos[last] = 0;
      this.heapSiftDown(0);
    }
    return top;
  }
  heapBuild() {
    this.heap = [];
    this.heapPos = new Array(this.nVars + 1).fill(-1);
    for (let v = 1; v <= this.nVars; v++) {
      if (this.assigns[v] === 0) { this.heapPos[v] = this.heap.length; this.heap.push(v); }
    }
    for (let i = (this.heap.length >> 1) - 1; i >= 0; i--) this.heapSiftDown(i);
  }

  addClause(lits, learnt = false) {
    if (!learnt) {
      let w = 0;
      for (let i = 0; i < lits.length; i++) {
        const l = lits[i];
        const val = this.litVal(l);
        if (val === 1) return -1;
        if (val === -1) continue;
        lits[w++] = l;
      }
      lits.length = w;
      for (let i = 0; i < lits.length; i++) {
        for (let j = i + 1; j < lits.length; j++) {
          if (lits[j] === lits[i]) { lits[j] = lits[lits.length - 1]; lits.length--; j--; }
          else if (lits[j] === (lits[i] ^ 1)) return -1;
        }
      }
      if (lits.length === 0) { this.ok = false; return -1; }
      if (lits.length === 1) { if (!this.enqueue(lits[0], -1)) this.ok = false; return -1; }
    }
    const id = this.cOff.length;
    const off = this.pool.length;
    for (const l of lits) this.pool.push(l);
    this.cOff.push(off);
    this.cLen.push(lits.length);
    this.cLearnt.push(learnt);
    this.cAct.push(0);
    this.cLBD.push(0);
    this.cDeleted.push(false);
    if (learnt) this.nLearntAlive++;
    if (this.watchers) this.attachWatcher(id);
    return id;
  }

  attachWatcher(id) {
    const off = this.cOff[id];
    const l0 = this.pool[off], l1 = this.pool[off + 1];
    this.watchers[l0 ^ 1].push(id, l1);
    this.watchers[l1 ^ 1].push(id, l0);
  }

  buildWatchers() {
    this.watchers = new Array(2 * this.nVars + 2);
    for (let i = 0; i < this.watchers.length; i++) this.watchers[i] = [];
    for (let id = 0; id < this.cOff.length; id++) {
      if (!this.cDeleted[id]) this.attachWatcher(id);
    }
  }

  propagate() {
    const pool = this.pool, cOff = this.cOff, cLen = this.cLen, cDeleted = this.cDeleted;
    const assigns = this.assigns, level = this.level, reason = this.reason, trail = this.trail;
    const watchers = this.watchers;
    const dl = this.trailLim.length;
    while (this.qhead < trail.length) {
      const p = trail[this.qhead++];
      const ws = watchers[p];
      if (!ws) continue;
      let i = 0, j = 0;
      const n = ws.length;
      outer: while (i < n) {
        const blocker = ws[i + 1];
        {
          const ba = assigns[blocker >> 1];
          if (ba !== 0 && ((blocker & 1) === 0 ? ba : -ba) === 1) { ws[j] = ws[i]; ws[j + 1] = blocker; j += 2; i += 2; continue; }
        }
        const cid = ws[i];
        if (cDeleted[cid]) { i += 2; continue; }
        const off = cOff[cid];
        const len = cLen[cid];
        if (pool[off] === (p ^ 1)) { pool[off] = pool[off + 1]; pool[off + 1] = p ^ 1; }
        const first = pool[off];
        ws[j] = cid; ws[j + 1] = first;
        const fa = assigns[first >> 1];
        const fval = fa === 0 ? 0 : ((first & 1) === 0 ? fa : -fa);
        if (fval === 1) { j += 2; i += 2; continue; }
        for (let k = 2; k < len; k++) {
          const lk = pool[off + k];
          const ka = assigns[lk >> 1];
          if (ka === 0 || ((lk & 1) === 0 ? ka : -ka) !== -1) {
            const tmp = pool[off + 1]; pool[off + 1] = lk; pool[off + k] = tmp;
            watchers[lk ^ 1].push(cid, first);
            i += 2;
            continue outer;
          }
        }
        if (fval === -1) {
          j += 2; i += 2;
          while (i < n) { ws[j] = ws[i]; ws[j + 1] = ws[i + 1]; j += 2; i += 2; }
          ws.length = j;
          this.qhead = trail.length;
          return cid;
        }
        const fv = first >> 1;
        assigns[fv] = (first & 1) === 0 ? 1 : -1;
        level[fv] = dl;
        reason[fv] = cid;
        trail.push(first);
        j += 2; i += 2;
      }
      ws.length = j;
    }
    return -1;
  }

  varBump(v) {
    this.activity[v] += this.isPrimary[v] ? this.varInc * 1024 : this.varInc;
    if (this.activity[v] > 1e100) {
      for (let i = 1; i <= this.nVars; i++) this.activity[i] *= 1e-100;
      this.varInc *= 1e-100;
    }
    if (this.heapPos[v] !== -1) this.heapSiftUp(this.heapPos[v]);
  }
  varDecay() { this.varInc *= 1 / 0.95; }

  claBump(id) {
    this.cAct[id] += this.claInc;
    if (this.cAct[id] > 1e20) {
      for (let i = 0; i < this.cAct.length; i++) if (this.cLearnt[i]) this.cAct[i] *= 1e-20;
      this.claInc *= 1e-20;
    }
  }
  claDecay() { this.claInc *= 1 / 0.999; }

  analyze(conflId) {
    const pool = this.pool, cOff = this.cOff, cLen = this.cLen;
    const learnt = [0];
    let idx = this.trail.length - 1;
    let pathC = 0;
    let p = -1;
    const seen = new Uint8Array(this.nVars + 1);
    let backLevel = 0;
    let cl = conflId;
    this.claBump(cl);
    for (;;) {
      const off = cOff[cl], len = cLen[cl];
      const start = p === -1 ? 0 : 1;
      for (let j = start; j < len; j++) {
        const q = pool[off + j];
        const v = q >> 1;
        if (!seen[v] && this.level[v] > 0) {
          seen[v] = 1;
          this.varBump(v);
          if (this.level[v] >= this.trailLim.length) pathC++;
          else {
            learnt.push(q);
            if (this.level[v] > backLevel) backLevel = this.level[v];
          }
        }
      }
      while (!seen[this.trail[idx--] >> 1]) { /* skip unseen */ }
      p = this.trail[idx + 1];
      seen[p >> 1] = 0;
      pathC--;
      if (pathC <= 0) break;
      cl = this.reason[p >> 1];
      this.claBump(cl);
    }
    learnt[0] = p ^ 1;
    this.lvlCur++;
    let lbd = 0;
    for (let j = 0; j < learnt.length; j++) {
      const lv = this.level[learnt[j] >> 1];
      if (this.lvlStamp[lv] !== this.lvlCur) { this.lvlStamp[lv] = this.lvlCur; lbd++; }
    }
    return { learnt, backLevel, lbd };
  }

  learntCount() { return this.nLearntAlive; }

  reduceDB() {
    const learnts = [];
    for (let i = 0; i < this.cLearnt.length; i++) {
      if (this.cLearnt[i] && !this.cDeleted[i] && this.cLen[i] > 2 && this.cLBD[i] > 2) learnts.push(i);
    }
    learnts.sort((a, b) => (this.cLBD[b] - this.cLBD[a]) || (this.cAct[a] - this.cAct[b]));
    const removeN = (learnts.length / 2) | 0;
    for (let k = 0; k < removeN; k++) {
      const id = learnts[k];
      let locked = false;
      const off = this.cOff[id], len = this.cLen[id];
      for (let j = 0; j < len; j++) {
        const v = this.pool[off + j] >> 1;
        if (this.reason[v] === id && this.assigns[v] !== 0) { locked = true; break; }
      }
      if (!locked) { this.cDeleted[id] = true; this.nLearntAlive--; }
    }
  }

  // Returns the model (assigns array) on SAT, null on UNSAT, undefined
  // when the conflict budget runs out.
  solve(maxConflicts) {
    if (!this.ok) return null;
    this.buildWatchers();
    this.heapBuild();
    this.lvlStamp = new Int32Array(this.nVars + 2);
    this.lvlCur = 0;
    let conflictsSinceRestart = 0;
    let learntSize = Math.max(200, (this.cOff.length / 3) | 0);
    const lbdQueue = [];
    let lbdQueueSum = 0;
    let lbdGlobalSum = 0;
    let lbdGlobalCount = 0;
    for (;;) {
      const confl = this.propagate();
      if (confl !== -1) {
        this.conflicts++;
        conflictsSinceRestart++;
        if (this.trailLim.length === 0) return null;
        if (this.conflicts >= maxConflicts) return undefined;
        const { learnt, backLevel, lbd } = this.analyze(confl);
        lbdQueue.push(lbd); lbdQueueSum += lbd;
        if (lbdQueue.length > 50) lbdQueueSum -= lbdQueue.shift();
        lbdGlobalSum += lbd; lbdGlobalCount++;
        if (learnt.length === 1) {
          this.cancelUntil(0);
          if (!this.enqueue(learnt[0], -1)) return null;
        } else {
          this.cancelUntil(backLevel);
          const id = this.addClause(learnt, true);
          this.cLBD[id] = lbd;
          this.enqueue(learnt[0], id);
        }
        this.varDecay();
        this.claDecay();
        let restart = false;
        if (lbdQueue.length === 50 && conflictsSinceRestart >= 50) {
          const recentAvg = lbdQueueSum / 50;
          const globalAvg = lbdGlobalSum / lbdGlobalCount;
          if (recentAvg * 0.8 > globalAvg) restart = true;
        }
        if (conflictsSinceRestart >= 10000) restart = true;
        if (restart) {
          this.cancelUntil(0);
          conflictsSinceRestart = 0;
          lbdQueue.length = 0; lbdQueueSum = 0;
          if (this.learntCount() > learntSize) { this.reduceDB(); learntSize = (learntSize * 1.1) | 0; }
        }
      } else {
        if (this.trail.length === this.nVars) {
          const model = this.assigns.slice();
          this.cancelUntil(0);
          return model;
        }
        let v = -1;
        while (this.heap.length > 0) {
          const cand = this.heapRemoveMax();
          if (this.assigns[cand] === 0) { v = cand; break; }
        }
        if (v === -1) {
          const model = this.assigns.slice();
          this.cancelUntil(0);
          return model;
        }
        this.trailLim.push(this.trail.length);
        const lit = this.polarity[v] ? v * 2 : v * 2 + 1;
        this.enqueue(lit, -1);
      }
    }
  }
}

// ------------------------------------------------- automaton encoding ---
//
// For one line, states are (j, r): j blocks completed, current run of
// block j+1 has length r (r = 0: in a gap). S[i][s] means "after i cells
// the automaton is in state s". For every state s' at position i+1 the
// clauses encode S[i+1][s'] <-> OR over incoming transitions (S[i][s] AND
// cell literal), distributed over the (at most two) incoming transitions,
// plus the unit S[0][init] and the accept clause at i = n. Only states
// whose feasible position window [minPre, n - minSuf] contains i get a var.

const satPos = (v) => v * 2;
const satNeg = (v) => v * 2 + 1;

function encodeLineAutomaton(solver, cellVars, blocks) {
  const n = cellVars.length;
  const m = blocks.length;
  if (m === 0) {
    for (const cv of cellVars) solver.addClause([satNeg(cv)]);
    return;
  }
  const id = new Map();
  const states = [];
  for (let j = 0; j <= m; j++) {
    const rmax = j < m ? blocks[j] : 0;
    for (let r = 0; r <= rmax; r++) { id.set(j + ',' + r, states.length); states.push([j, r]); }
  }
  const S = states.length;
  const trans = new Int32Array(S * 2); // [onEmpty, onFilled] per state
  for (let si = 0; si < S; si++) {
    const [j, r] = states[si];
    let e = -1, f = -1;
    if (r === 0) { e = id.get(j + ',0'); if (j < m) f = id.get(j + ',1'); }
    else if (r < blocks[j]) { f = id.get(j + ',' + (r + 1)); }
    else { e = id.get((j + 1) + ',0'); }
    trans[si * 2] = e; trans[si * 2 + 1] = f;
  }
  const INF = 1e9;
  const acceptA = id.get(m + ',0');
  const acceptB = id.get((m - 1) + ',' + blocks[m - 1]);
  const minSuf = new Array(S).fill(INF);
  minSuf[acceptA] = 0; minSuf[acceptB] = 0;
  for (let changed = true; changed;) {
    changed = false;
    for (let s = 0; s < S; s++) for (let k = 0; k < 2; k++) {
      const t = trans[s * 2 + k];
      if (t >= 0 && minSuf[t] + 1 < minSuf[s]) { minSuf[s] = minSuf[t] + 1; changed = true; }
    }
  }
  const minPre = new Array(S).fill(INF);
  minPre[id.get('0,0')] = 0;
  for (let changed = true; changed;) {
    changed = false;
    for (let s = 0; s < S; s++) for (let k = 0; k < 2; k++) {
      const t = trans[s * 2 + k];
      if (t >= 0 && minPre[s] + 1 < minPre[t]) { minPre[t] = minPre[s] + 1; changed = true; }
    }
  }
  const sVar = new Array((n + 1) * S).fill(-1);
  for (let s = 0; s < S; s++) {
    const lo = minPre[s], hi = n - minSuf[s];
    for (let i = lo; i <= hi; i++) sVar[i * S + s] = solver.newVar();
  }
  const init = id.get('0,0');
  solver.addClause([satPos(sVar[0 * S + init])]);
  const accLits = [];
  if (sVar[n * S + acceptA] !== -1) accLits.push(satPos(sVar[n * S + acceptA]));
  if (sVar[n * S + acceptB] !== -1) accLits.push(satPos(sVar[n * S + acceptB]));
  solver.addClause(accLits);
  const incoming = new Array(S);
  for (let s = 0; s < S; s++) incoming[s] = [];
  for (let s = 0; s < S; s++) {
    const e = trans[s * 2], f = trans[s * 2 + 1];
    if (e >= 0) incoming[e].push([s, 0]);
    if (f >= 0) incoming[f].push([s, 1]);
  }
  for (let i = 0; i < n; i++) {
    const cellPos = satPos(cellVars[i]);
    const cellNeg = satNeg(cellVars[i]);
    for (let sp = 0; sp < S; sp++) {
      const vTo = sVar[(i + 1) * S + sp];
      if (vTo === -1) continue;
      const inc = [];
      for (const [s, v] of incoming[sp]) {
        const vFrom = sVar[i * S + s];
        if (vFrom !== -1) inc.push([vFrom, v]);
      }
      if (inc.length === 0) { solver.addClause([satNeg(vTo)]); continue; }
      const litOf = (v) => (v === 1 ? cellPos : cellNeg);
      if (inc.length === 1) {
        const [s1, v1] = inc[0];
        solver.addClause([satNeg(vTo), satPos(s1)]);
        solver.addClause([satNeg(vTo), litOf(v1)]);
        solver.addClause([satNeg(s1), litOf(v1) ^ 1, satPos(vTo)]);
      } else {
        const [s1, v1] = inc[0];
        const [s2, v2] = inc[1];
        const l1 = litOf(v1), l2 = litOf(v2);
        solver.addClause([satNeg(vTo), satPos(s1), satPos(s2)]);
        solver.addClause([satNeg(vTo), satPos(s1), l2]);
        solver.addClause([satNeg(vTo), l1, satPos(s2)]);
        solver.addClause([satNeg(vTo), l1, l2]);
        solver.addClause([satNeg(s1), l1 ^ 1, satPos(vTo)]);
        solver.addClause([satNeg(s2), l2 ^ 1, satPos(vTo)]);
      }
    }
  }
}

// Engine 2: encode the whole puzzle and run CDCL under a work budget
// measured in conflict x clause units. Returns { grid, units } — grid
// null when not solved; units is what the run actually consumed.
function solvePuzzleSat(puzzle, unitBudget) {
  const { width: W, height: H, rows, cols } = puzzle;
  const solver = new SatSolver();
  const cellVar = new Int32Array(W * H);
  for (let i = 0; i < W * H; i++) {
    cellVar[i] = solver.newVar();
    solver.markPrimary(cellVar[i]);
    solver.polarity[cellVar[i]] = true; // filled first (~0.51 density)
  }
  for (let y = 0; y < H; y++) {
    const line = [];
    for (let x = 0; x < W; x++) line.push(cellVar[y * W + x]);
    encodeLineAutomaton(solver, line, rows[y]);
  }
  for (let x = 0; x < W; x++) {
    const line = [];
    for (let y = 0; y < H; y++) line.push(cellVar[y * W + x]);
    encodeLineAutomaton(solver, line, cols[x]);
  }
  const clauses = solver.cOff.length;
  const maxConflicts = Math.floor((unitBudget * 1000) / clauses);
  if (maxConflicts <= 0) return { grid: null, units: 0 };
  const model = solver.solve(maxConflicts);
  const units = Math.floor((solver.conflicts * clauses) / 1000);
  if (!model) return { grid: null, units };
  const grid = new Int8Array(W * H);
  for (let i = 0; i < W * H; i++) grid[i] = model[cellVar[i]] === 1 ? FILLED : EMPTY;
  if (!verifyAll(grid, W, H, rows, cols)) return { grid: null, units };
  return { grid, units };
}

// -------------------------------------------------------------------- main ---
//
// Engine 1 handles every puzzle up to CLASSIC_MAX_CELLS cells. Engine 2
// then attacks the rest, smallest first, under a shared work budget
// measured in conflict x clause units (a deterministic proxy for time:
// on the build machine a big puzzle costs ~2.7 microseconds per unit, so
// SAT_UNIT_BUDGET 16,000,000 caps engine 2 at roughly 45 seconds worst
// case; in practice a solved puzzle stops far earlier).

const CLASSIC_MAX_CELLS = 2500;
const SAT_UNIT_BUDGET = 16000000;

const ids = readdirSync(INPUT_DIR).sort();
const puzzles = ids.map((id) => ({
  id,
  puzzle: parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8')),
  grid: null,
}));

for (const entry of puzzles) {
  const { width: W, height: H } = entry.puzzle;
  if (W * H <= CLASSIC_MAX_CELLS) entry.grid = tryClassic(entry.puzzle);
}

const rest = puzzles
  .filter((e) => !e.grid)
  .sort((a, b) => a.puzzle.width * a.puzzle.height - b.puzzle.width * b.puzzle.height);
let unitsLeft = SAT_UNIT_BUDGET;
for (const entry of rest) {
  if (unitsLeft <= 0) break;
  const r = solvePuzzleSat(entry.puzzle, unitsLeft);
  unitsLeft -= r.units;
  if (r.grid) entry.grid = r.grid;
}

for (const entry of puzzles) {
  const grid = entry.grid ?? fallbackGrid(entry.puzzle);
  mkdirSync(join(OUTPUT_DIR, entry.id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, entry.id, 'solution.txt'), render(grid, entry.puzzle.width, entry.puzzle.height));
}

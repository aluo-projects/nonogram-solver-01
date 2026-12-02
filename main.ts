// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Approach (written from scratch for this competition):
//   - Exact line solver: for one row/column, a prefix/suffix DP over the block
//     clues decides for every cell whether it can be filled and whether it can
//     be empty in some placement consistent with the cells already known.
//     Cells forced one way are fixed; a line with no consistent placement is
//     a contradiction. Scratch buffers are reused, so a line solve is cheap.
//   - Propagation: rows and columns are re-solved to a fixed point, with a
//     dirty-line queue so a change only re-solves the lines it touches.
//   - Probing: at a search node, every unknown cell is tried both ways (with
//     propagation); a value that contradicts is ruled out, and the cells both
//     trials agree on are fixed. Probing repeats until a full pass moves
//     nothing.
//   - Search: depth-first, branching on a cell of the most constrained line
//     (fewest unknowns), filled first. Work is budgeted by a deterministic
//     count of line solves, never by wall time, so two runs of the program
//     produce byte-identical output and a harder final set degrades to a
//     valid (if partial) answer instead of a timeout: every puzzle always
//     gets a well-formed solution.txt.
//
// Input:  /input/<id>/puzzle.txt per instance ("<width> <height>", then one
//   clue line per row, then one per column; an empty clue is "0").
// Output: /output/<id>/solution.txt, one line per row of '#' / '.'.
//
// Runs as: node /bot/main.ts (Node 22; plain JavaScript in a .ts file, so
// type stripping is a no-op). Only node:fs / node:path are used.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

// Deterministic work budgets, counted in line solves (never wall time).
// The practice set needs ~90k line solves for the six smaller puzzles; the
// four large ones are probe-resistant, so each gets a capped share and then
// falls back to its best partial grid rather than eating the whole budget.
const WORK_PER_PUZZLE = 400000;
const WORK_TOTAL = 1600000;

let workLeft = WORK_TOTAL;
let outOfWork = false;

// ---------------------------------------------------------------- puzzle ---

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

// ------------------------------------------------------------ line solver ---
//
// Scratch, reused across calls (solveLine is never re-entered). Lines are at
// most 70 cells with at most ~35 blocks, so 128 is ample headroom.
const MAXL = 128;
const prefBuf = new Uint8Array((MAXL + 1) * (MAXL + 1));
const suffBuf = new Uint8Array((MAXL + 1) * (MAXL + 1));
const zeroPrefBuf = new Int32Array(MAXL + 1);
const canEmptyBuf = new Uint8Array(MAXL);
const fillMarkBuf = new Int32Array(MAXL + 1);

// Solve one line exactly. `known` is an Int8Array of UNKNOWN / EMPTY /
// FILLED, `blocks` the clue's block lengths. Writes the forced value of each
// cell into `out` (UNKNOWN where not forced). Returns false on contradiction.
function solveLine(known, blocks, out) {
  if (outOfWork) return false;
  workLeft--;
  if (workLeft < 0) { outOfWork = true; return false; }
  const n = known.length;
  const m = blocks.length;
  const S = MAXL + 1;
  for (let i = 0; i < n; i++) zeroPrefBuf[i + 1] = zeroPrefBuf[i] + (known[i] === EMPTY ? 1 : 0);
  const blockOk = (s, len) => zeroPrefBuf[s + len] - zeroPrefBuf[s] === 0;

  // pref[j][i]: the first j blocks fit inside the first i cells, with every
  // cell of those i not covered by a block able to be empty (not FILLED).
  for (let i = 0; i <= n; i++) prefBuf[i] = known[i - 1] !== FILLED && (i === 0 || prefBuf[i - 1] === 1) ? 1 : 0;
  // (row 0 handled above: pref[0][i] = no FILLED in [0, i))
  for (let j = 1; j <= m; j++) {
    const b = blocks[j - 1];
    const row = j * S;
    const prev = (j - 1) * S;
    prefBuf[row] = 0; // no blocks fit in zero cells when j >= 1 (scratch reuse)
    for (let i = 1; i <= n; i++) {
      let ok = 0;
      if (prefBuf[row + i - 1] && known[i - 1] !== FILLED) ok = 1;
      if (!ok) {
        const s = i - b;
        if (s >= 0 && blockOk(s, b)) {
          if (s === 0) {
            if (j === 1) ok = 1;
          } else if (prefBuf[prev + s - 1] && known[s - 1] !== FILLED) {
            ok = 1; // separator cell s-1 empty, first j-1 blocks before it.
          }
        }
      }
      prefBuf[row + i] = ok;
    }
  }
  if (!prefBuf[m * S + n]) return false;

  // suff[j][i]: blocks j..m-1 fit inside cells [i, n), with every cell of
  // that range not covered by a block able to be empty.
  for (let i = 0; i <= n; i++) suffBuf[m * S + i] = 1;
  for (let i = n - 1; i >= 0; i--) suffBuf[m * S + i] = suffBuf[m * S + i + 1] && known[i] !== FILLED ? 1 : 0;
  for (let j = m - 1; j >= 0; j--) {
    const b = blocks[j];
    const row = j * S;
    const next = (j + 1) * S;
    suffBuf[row + n] = 0; // blocks remain but no cells left (scratch reuse)
    for (let i = n - 1; i >= 0; i--) {
      let ok = 0;
      if (suffBuf[row + i + 1] && known[i] !== FILLED) ok = 1;
      if (!ok) {
        const e = i + b;
        if (e <= n && blockOk(i, b)) {
          if (e === n) {
            if (j === m - 1) ok = 1;
          } else if (known[e] !== FILLED && suffBuf[next + e + 1]) {
            ok = 1; // separator cell e empty, remaining blocks after it.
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

// ------------------------------------------------------------- propagation ---

// Propagate line solving to a fixed point, starting from the dirty lines
// given (all of them when the arrays are all 1). Mutates grid in place.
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

// Line solving with one cell set, on a copy: the copy and its status.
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

// ----------------------------------------------------------------- probing ---

// Line solving, then probing: each unknown cell tried both ways; a value
// that contradicts is ruled out, the cells both trials agree on are set.
// Repeats until a full pass moves nothing. Mutates grid in place.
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

// ------------------------------------------------------------------ search ---

// The unknown cell to branch on: the first unknown cell of the line with the
// fewest unknown cells.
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

// Depth-first search for one solution. Returns a solved grid or null.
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

function solvePuzzle(puzzle) {
  const { width: W, height: H, rows, cols } = puzzle;
  workLeft = Math.min(workLeft, WORK_PER_PUZZLE);
  outOfWork = false;
  const grid = new Int8Array(W * H).fill(UNKNOWN);
  const solved = dfs(puzzle, grid);
  if (solved) return solved;
  // Budget exhausted or no solution found: fall back to plain propagation
  // so the answer at least respects every forced cell.
  workLeft = Math.max(workLeft, 20000);
  outOfWork = false;
  const g = new Int8Array(W * H).fill(UNKNOWN);
  propagate(g, W, H, rows, cols, new Uint8Array(H).fill(1), new Uint8Array(W).fill(1));
  for (let i = 0; i < W * H; i++) if (g[i] === UNKNOWN) g[i] = EMPTY;
  return g;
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

// -------------------------------------------------------------------- main ---

const ids = readdirSync(INPUT_DIR).sort();
for (const id of ids) {
  const puzzle = parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
  const solved = solvePuzzle(puzzle);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), render(solved, puzzle.width, puzzle.height));
}

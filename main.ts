// Nonogram solver: DP line solving to a fixed point, full probing, then
// deterministic DFS on the most-constrained unknown cell. Stdlib only.
// Reads /input/<id>/puzzle.txt (i001..i010), writes /output/<id>/solution.txt.
// Deterministic: search is budgeted by work (propagation calls), never by the
// wall clock, so two runs write byte-identical output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? process.env.INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? process.env.OUTPUT_DIR ?? '/output';

// Deterministic work budgets. A run past the 60 s wall earns nothing on ANY
// instance, so budgets scale DOWN with puzzle size: small puzzles solve in a
// handful of calls, medium ones get a real search, and the 60-70 puzzles get
// only a bounded attempt (they resist every method tried) so the total run
// stays well inside the wall even on a slower 1-CPU grader.
const MAX_PROBE_ROUNDS = 12;

let propagateCalls = 0;

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [w, h] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    w, h,
    rows: lines.slice(1, 1 + h).map(clue),
    cols: lines.slice(1 + h, 1 + h + w).map(clue),
  };
}

class Solver {
  constructor(p) {
    this.w = p.w; this.h = p.h;
    this.rows = p.rows; this.cols = p.cols;
    this.grid = new Int8Array(p.w * p.h).fill(-1);
    this.unknown = p.w * p.h;
    const side = Math.max(p.w, p.h);
    this.maxProp = side <= 30 ? 20000 : side <= 50 ? 8000 : 800;
    this.maxNodes = side <= 30 ? 20000 : side <= 50 ? 4000 : 25;
    this.maxProbeTests = side <= 50 ? 4000 : 300;
    this.rowBuf = new Int8Array(Math.max(p.w, p.h));
    this.colBuf = new Int8Array(Math.max(p.w, p.h));
    // Reusable scratch for the line DP: sized for the longest line / most blocks.
    let maxK = 0;
    for (const c of [...p.rows, ...p.cols]) if (c.length > maxK) maxK = c.length;
    const maxN = Math.max(p.w, p.h);
    this._maxK = maxK;
    this._pref = new Uint8Array((maxN + 1) * (maxK + 1));
    this._suff = new Uint8Array((maxN + 1) * (maxK + 1));
    this._badFill = new Int16Array(maxN + 1);
    this._cover = new Int16Array(maxN + 1);
    this._rowQ = [];
    this._colQ = [];
    this._inRow = new Uint8Array(p.h);
    this._inCol = new Uint8Array(p.w);
  }

  // Solve one line in place on `cells` (length n, -1 unknown, 0 empty, 1 filled).
  // Returns 1 if any cell changed, 0 if no change, -1 on contradiction.
  // DP: pref[i][j] = first j blocks fit in cells [0..i); suff[i][j] = blocks j.. fit in [i..n).
  solveLine(cells, n, clue) {
    const k = clue.length;
    const stride = k + 1;
    const pref = this._pref;
    const suff = this._suff;
    const badFill = this._badFill;
    for (let i = 0; i < n; i++) badFill[i + 1] = badFill[i] + (cells[i] === 0 ? 1 : 0);
    pref[0] = 1;
    for (let j = 1; j <= k; j++) pref[j] = 0; // fresh boundary: stale reuse would corrupt canEmpty/canFill
    for (let i = 1; i <= n; i++) {
      pref[i * stride] = (cells[i - 1] !== 1 && pref[(i - 1) * stride]) ? 1 : 0;
      for (let j = 1; j <= k; j++) {
        let v = 0;
        if (cells[i - 1] !== 1 && pref[(i - 1) * stride + j]) v = 1;
        else {
          const L = clue[j - 1];
          if (i >= L && badFill[i] - badFill[i - L] === 0) {
            if (i - L === 0) { if (j === 1) v = 1; }
            else if (cells[i - L - 1] !== 1 && pref[(i - L - 1) * stride + (j - 1)]) v = 1;
          }
        }
        pref[i * stride + j] = v;
      }
    }
    if (!pref[n * stride + k]) return -1;
    suff[n * stride + k] = 1;
    for (let j = 0; j < k; j++) suff[n * stride + j] = 0; // fresh boundary (see above)
    for (let i = n - 1; i >= 0; i--) {
      suff[i * stride + k] = (cells[i] !== 1 && suff[(i + 1) * stride + k]) ? 1 : 0;
      for (let j = k - 1; j >= 0; j--) {
        let v = 0;
        if (cells[i] !== 1 && suff[(i + 1) * stride + j]) v = 1;
        else {
          const L = clue[j];
          if (i + L <= n && badFill[i + L] - badFill[i] === 0) {
            if (i + L === n) { if (j + 1 === k) v = 1; }
            else if (cells[i + L] !== 1 && suff[(i + L + 1) * stride + (j + 1)]) v = 1;
          }
        }
        suff[i * stride + j] = v;
      }
    }

    let changed = 0;
    // Fillable cells via block-placement coverage, O(n*k): for each block and
    // start, mark the covered span in a difference array, then prefix-sum.
    const cover = this._cover;
    cover.fill(0, 0, n + 1);
    for (let j = 0; j < k; j++) {
      const L = clue[j];
      for (let s = 0; s + L <= n; s++) {
        if (badFill[s + L] - badFill[s] !== 0) continue;
        const before = s === 0 ? j === 0 : (cells[s - 1] !== 1 && pref[(s - 1) * stride + j]);
        if (!before) continue;
        const after = s + L === n ? j + 1 === k : (cells[s + L] !== 1 && suff[(s + L + 1) * stride + (j + 1)]);
        if (!after) continue;
        cover[s]++; cover[s + L]--;
      }
    }
    let run = 0;
    for (let i = 0; i < n; i++) {
      run += cover[i];
      if (cells[i] !== -1) continue;
      let canEmpty = false;
      for (let j = 0; j <= k; j++) {
        if (pref[i * stride + j] && suff[(i + 1) * stride + j]) { canEmpty = true; break; }
      }
      const canFill = run > 0;
      if (!canEmpty && !canFill) return -1;
      if (canFill && !canEmpty) { cells[i] = 1; changed = 1; }
      else if (canEmpty && !canFill) { cells[i] = 0; changed = 1; }
    }
    return changed;
  }

  // Propagate to a fixed point. Returns 1 solved, 0 stuck, -1 contradiction.
  // seedY/seedX: when >= 0, only that row and column are seeded (the grid is
  // already at a fixed point except for the one changed cell); otherwise all lines.
  propagate(seedY = -1, seedX = -1) {
    propagateCalls++;
    const { w, h, grid } = this;
    const rowQ = this._rowQ;
    const colQ = this._colQ;
    const inRow = this._inRow;
    const inCol = this._inCol;
    rowQ.length = 0; colQ.length = 0;
    inRow.fill(0); inCol.fill(0);
    // Seed values: >= 0 one line, -2 every line of that orientation, -1/-1 all lines.
    if (seedY === -2) { for (let y = 0; y < h; y++) { rowQ.push(y); inRow[y] = 1; } }
    else if (seedY >= 0) { rowQ.push(seedY); inRow[seedY] = 1; }
    if (seedX === -2) { for (let x = 0; x < w; x++) { colQ.push(x); inCol[x] = 1; } }
    else if (seedX >= 0) { colQ.push(seedX); inCol[seedX] = 1; }
    if (seedY === -1 && seedX === -1) {
      for (let y = 0; y < h; y++) { rowQ.push(y); inRow[y] = 1; }
      for (let x = 0; x < w; x++) { colQ.push(x); inCol[x] = 1; }
    }
    while (rowQ.length || colQ.length) {
      while (rowQ.length) {
        const y = rowQ.pop();
        inRow[y] = 0;
        for (let x = 0; x < w; x++) this.rowBuf[x] = grid[y * w + x];
        const r = this.solveLine(this.rowBuf, w, this.rows[y]);
        if (r === -1) return -1;
        if (r === 1) {
          for (let x = 0; x < w; x++) {
            if (grid[y * w + x] === -1 && this.rowBuf[x] !== -1) {
              grid[y * w + x] = this.rowBuf[x];
              this.unknown--;
              if (!inCol[x]) { colQ.push(x); inCol[x] = 1; }
            }
          }
        }
      }
      while (colQ.length) {
        const x = colQ.pop();
        inCol[x] = 0;
        for (let y = 0; y < h; y++) this.colBuf[y] = grid[y * w + x];
        const r = this.solveLine(this.colBuf, h, this.cols[x]);
        if (r === -1) return -1;
        if (r === 1) {
          for (let y = 0; y < h; y++) {
            if (grid[y * w + x] === -1 && this.colBuf[y] !== -1) {
              grid[y * w + x] = this.colBuf[y];
              this.unknown--;
              if (!inRow[y]) { rowQ.push(y); inRow[y] = 1; }
            }
          }
        }
      }
    }
    return this.unknown === 0 ? 1 : 0;
  }

  unknownCells() {
    const out = [];
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === -1) out.push(i);
    return out;
  }

  // Count placements of a line consistent with known cells, capped at `cap`.
  // Cheap DP (O(n*k)); used to pick the branch line before enumerating it.
  countPlacements(cells, n, clue, cap) {
    const k = clue.length;
    const dp = new Float64Array((n + 1) * (k + 1));
    const badFill = this._badFill;
    for (let i = 0; i < n; i++) badFill[i + 1] = badFill[i] + (cells[i] === 0 ? 1 : 0);
    dp[0] = 1;
    for (let i = 1; i <= n; i++) {
      dp[i * (k + 1)] = cells[i - 1] !== 1 ? dp[(i - 1) * (k + 1)] : 0;
      for (let j = 1; j <= k; j++) {
        let v = 0;
        if (cells[i - 1] !== 1) v += dp[(i - 1) * (k + 1) + j];
        const L = clue[j - 1];
        if (i >= L && badFill[i] - badFill[i - L] === 0) {
          if (i - L === 0) { if (j === 1) v += 1; }
          else if (cells[i - L - 1] !== 1) v += dp[(i - L - 1) * (k + 1) + (j - 1)];
        }
        dp[i * (k + 1) + j] = v > cap ? cap : v;
      }
    }
    return dp[n * (k + 1) + k];
  }

  // Cheap feasibility check for one line: does ANY placement of `clue` fit the
  // known cells? Only the forward DP (no per-cell possibilities), O(n*k).
  lineFeasible(cells, n, clue) {
    const k = clue.length;
    const stride = k + 1;
    const pref = this._pref;
    const badFill = this._badFill;
    for (let i = 0; i < n; i++) badFill[i + 1] = badFill[i] + (cells[i] === 0 ? 1 : 0);
    pref[0] = 1;
    for (let j = 1; j <= k; j++) pref[j] = 0;
    for (let i = 1; i <= n; i++) {
      pref[i * stride] = (cells[i - 1] !== 1 && pref[(i - 1) * stride]) ? 1 : 0;
      for (let j = 1; j <= k; j++) {
        let v = 0;
        if (cells[i - 1] !== 1 && pref[(i - 1) * stride + j]) v = 1;
        else {
          const L = clue[j - 1];
          if (i >= L && badFill[i] - badFill[i - L] === 0) {
            if (i - L === 0) { if (j === 1) v = 1; }
            else if (cells[i - L - 1] !== 1 && pref[(i - L - 1) * stride + (j - 1)]) v = 1;
          }
        }
        pref[i * stride + j] = v;
      }
    }
    return pref[n * stride + k] === 1;
  }

  // Fill the shared pref/suff DP tables for one line; returns false when no
  // placement fits the known cells at all.
  computePrefSuff(cells, n, clue) {
    const k = clue.length;
    const stride = k + 1;
    const pref = this._pref;
    const suff = this._suff;
    const badFill = this._badFill;
    for (let i = 0; i < n; i++) badFill[i + 1] = badFill[i] + (cells[i] === 0 ? 1 : 0);
    pref[0] = 1;
    for (let j = 1; j <= k; j++) pref[j] = 0;
    for (let i = 1; i <= n; i++) {
      pref[i * stride] = (cells[i - 1] !== 1 && pref[(i - 1) * stride]) ? 1 : 0;
      for (let j = 1; j <= k; j++) {
        let v = 0;
        if (cells[i - 1] !== 1 && pref[(i - 1) * stride + j]) v = 1;
        else {
          const L = clue[j - 1];
          if (i >= L && badFill[i] - badFill[i - L] === 0) {
            if (i - L === 0) { if (j === 1) v = 1; }
            else if (cells[i - L - 1] !== 1 && pref[(i - L - 1) * stride + (j - 1)]) v = 1;
          }
        }
        pref[i * stride + j] = v;
      }
    }
    if (!pref[n * stride + k]) return false;
    suff[n * stride + k] = 1;
    for (let j = 0; j < k; j++) suff[n * stride + j] = 0;
    for (let i = n - 1; i >= 0; i--) {
      suff[i * stride + k] = (cells[i] !== 1 && suff[(i + 1) * stride + k]) ? 1 : 0;
      for (let j = k - 1; j >= 0; j--) {
        let v = 0;
        if (cells[i] !== 1 && suff[(i + 1) * stride + j]) v = 1;
        else {
          const L = clue[j];
          if (i + L <= n && badFill[i + L] - badFill[i] === 0) {
            if (i + L === n) { if (j + 1 === k) v = 1; }
            else if (cells[i + L] !== 1 && suff[(i + L + 1) * stride + (j + 1)]) v = 1;
          }
        }
        suff[i * stride + j] = v;
      }
    }
    return true;
  }

  // Enumerate all placements of a line consistent with known cells (as arrays
  // of 0/1), up to `cap` placements; returns null when there are more than cap.
  // Guided by the pref/suff tables, so every recursion step can complete:
  // enumeration time is proportional to the placements found, not the dead ends.
  enumPlacements(cells, n, clue, cap) {
    if (!this.computePrefSuff(cells, n, clue)) return [];
    const k = clue.length;
    const stride = k + 1;
    const pref = this._pref;
    const suff = this._suff;
    const badFill = this._badFill;
    const out = [];
    const cur = new Int8Array(n);
    const rec = (j, pos) => {
      if (out.length > cap) return;
      if (j === k) { out.push(Int8Array.from(cur)); return; }
      const L = clue[j];
      let rest = 0;
      for (let t = j + 1; t < k; t++) rest += clue[t] + 1;
      for (let s = pos; s + L + rest <= n; s++) {
        if (s > 0 && cells[s - 1] === 1) continue;
        if (badFill[s + L] - badFill[s] !== 0) continue;
        if (s + L < n && cells[s + L] === 1) continue;
        const before = s === 0 ? j === 0 : (cells[s - 1] !== 1 && pref[(s - 1) * stride + j]);
        if (!before) continue;
        const after = s + L === n ? j + 1 === k : (cells[s + L] !== 1 && suff[(s + L + 1) * stride + (j + 1)]);
        if (!after) continue;
        for (let t = 0; t < L; t++) cur[s + t] = 1;
        rec(j + 1, s + L + 1);
        for (let t = 0; t < L; t++) cur[s + t] = 0;
        if (out.length > cap) return;
        if (cells[s] === 1) break; // a filled cell must be covered by this block
      }
    };
    rec(0, 0);
    return out.length > cap ? null : out;
  }

  // Full probing: for unknown cells, try a value; if it contradicts, the
  // opposite value is forced. Repeats until a full pass fixes nothing.
  // Bounded by a deterministic test count and propagation budget.
  probe() {
    let tests = 0;
    let seedY = -1, seedX = -1;
    for (let round = 0; round < MAX_PROBE_ROUNDS; round++) {
      if (propagateCalls - this.budgetStart > this.maxProp) return 0;
      const st = this.propagate(seedY, seedX);
      if (st !== 0) return st;
      const { w, h, grid } = this;
      const rowK = new Int16Array(h);
      const colK = new Int16Array(w);
      for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) if (grid[y * w + x] !== -1) { rowK[y]++; colK[x]++; }
      const cells = this.unknownCells();
      cells.sort((a, b) => {
        const sa = rowK[(a / w) | 0] + colK[a % w];
        const sb = rowK[(b / w) | 0] + colK[b % w];
        return sb - sa || a - b;
      });
      let fixed = false;
      for (const idx of cells) {
        if (tests >= this.maxProbeTests) return 0;
        if (propagateCalls - this.budgetStart > this.maxProp) return 0;
        for (const val of [1, 0]) {
          tests++;
          const saved = grid.slice();
          const unkSaved = this.unknown;
          grid[idx] = val;
          this.unknown--;
          const r = this.propagate((idx / w) | 0, idx % w);
          if (r === 1) return 1; // the tried value solves it: keep this grid.
          if (r === -1) {
            // val contradicts: the opposite is forced.
            this.grid.set(saved);
            this.unknown = unkSaved;
            this.grid[idx] = 1 - val;
            this.unknown--;
            seedY = (idx / w) | 0; seedX = idx % w;
            fixed = true;
            break;
          }
          this.grid.set(saved);
          this.unknown = unkSaved;
        }
        if (fixed) break;
      }
      if (!fixed) return 0;
      // Keep seedY/seedX pointing at the fixed cell: the next round's
      // propagation only needs that row and column re-seeded.
    }
    return 0;
  }

  // DFS with a deterministic node budget. Branches on a whole line when its
  // placement count is small (each placement fixes the entire line), else on
  // the most-constrained unknown cell of the most-known line.
  dfs(nodes, budgetStart, seedY = -1, seedX = -1) {
    if (propagateCalls - budgetStart > this.maxProp) return null;
    const st = this.propagate(seedY, seedX);
    if (st === 1) return this.grid;
    if (st === -1) return null;
    if (nodes.count >= this.maxNodes) return null;
    nodes.count++;
    const { w, h, grid } = this;
    const rowK = new Int16Array(h);
    const colK = new Int16Array(w);
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) if (grid[y * w + x] !== -1) { rowK[y]++; colK[x]++; }
    // Branch-line candidates: the most-known rows and columns. Count each
    // cheaply (capped DP), then enumerate only the one with fewest placements.
    const cand = [];
    const rowOrder = [...Array(h).keys()].sort((a, b) => rowK[b] - rowK[a] || a - b).slice(0, 5);
    const colOrder = [...Array(w).keys()].sort((a, b) => colK[b] - colK[a] || a - b).slice(0, 5);
    for (const y of rowOrder) cand.push({ isRow: true, li: y });
    for (const x of colOrder) cand.push({ isRow: false, li: x });
    let branch = null;
    for (const c of cand) {
      const n2 = c.isRow ? w : h;
      const clue2 = c.isRow ? this.rows[c.li] : this.cols[c.li];
      const buf = c.isRow ? this.rowBuf : this.colBuf;
      if (c.isRow) { for (let x = 0; x < w; x++) buf[x] = grid[c.li * w + x]; }
      else { for (let y = 0; y < h; y++) buf[y] = grid[y * w + c.li]; }
      const cnt = this.countPlacements(buf, n2, clue2, 5000);
      if (cnt > 1 && cnt <= 5000 && (!branch || cnt < branch.count)) {
        branch = { isRow: c.isRow, li: c.li, count: cnt };
      }
    }
    if (branch) {
      const n2 = branch.isRow ? w : h;
      const clue2 = branch.isRow ? this.rows[branch.li] : this.cols[branch.li];
      const buf = branch.isRow ? this.rowBuf : this.colBuf;
      if (branch.isRow) { for (let x = 0; x < w; x++) buf[x] = grid[branch.li * w + x]; }
      else { for (let y = 0; y < h; y++) buf[y] = grid[y * w + branch.li]; }
      const placements = this.enumPlacements(buf, n2, clue2, 5000);
      if (placements && placements.length > 1) {
        branch.placements = placements;
      } else {
        branch = null;
      }
    }
    if (branch) {
      const { isRow, li, placements } = branch;
      const n = isRow ? w : h;
      // Order placements by column/row pressure: prefer filling cells where
      // the crossing line still needs filled cells (scores precomputed once).
      if (placements.length <= 5000) {
        const pressure = new Float64Array(n);
        if (isRow) {
          for (let x = 0; x < w; x++) {
            const target = this.cols[x].reduce((a, b) => a + b, 0);
            let filled = 0, unk = 0;
            for (let y = 0; y < h; y++) { if (grid[y * w + x] === 1) filled++; else if (grid[y * w + x] === -1) unk++; }
            pressure[x] = unk === 0 ? 0 : (target - filled) / unk;
          }
        } else {
          for (let y = 0; y < h; y++) {
            const target = this.rows[y].reduce((a, b) => a + b, 0);
            let filled = 0, unk = 0;
            for (let x = 0; x < w; x++) { if (grid[y * w + x] === 1) filled++; else if (grid[y * w + x] === -1) unk++; }
            pressure[y] = unk === 0 ? 0 : (target - filled) / unk;
          }
        }
        const scores = placements.map((pl) => {
          let s = 0;
          for (let i = 0; i < n; i++) if (pl[i] === 1) s += pressure[i];
          return s;
        });
        const order = placements.map((_, i) => i).sort((a, b) => scores[b] - scores[a] || a - b);
        const sorted = order.map((i) => placements[i]);
        placements.length = 0;
        for (const pl of sorted) placements.push(pl);
      }
      for (const pl of placements) {
        const saved = grid.slice();
        const unkSaved = this.unknown;
        if (isRow) {
          for (let x = 0; x < w; x++) if (grid[li * w + x] === -1) { grid[li * w + x] = pl[x]; this.unknown--; }
        } else {
          for (let y = 0; y < h; y++) if (grid[y * w + li] === -1) { grid[y * w + li] = pl[y]; this.unknown--; }
        }
        // Cheap forward check: every crossing line must still have at least
        // one feasible placement; otherwise this placement is dead without
        // paying for a full propagation.
        let ok = true;
        if (isRow) {
          for (let x = 0; x < w && ok; x++) {
            for (let y = 0; y < h; y++) this.colBuf[y] = grid[y * w + x];
            if (!this.lineFeasible(this.colBuf, h, this.cols[x])) ok = false;
          }
        } else {
          for (let y = 0; y < h && ok; y++) {
            for (let x = 0; x < w; x++) this.rowBuf[x] = grid[y * w + x];
            if (!this.lineFeasible(this.rowBuf, w, this.rows[y])) ok = false;
          }
        }
        if (ok) {
          const r = isRow
            ? this.dfs(nodes, budgetStart, -1, -2)
            : this.dfs(nodes, budgetStart, -2, -1);
          if (r) return r;
        }
        this.grid.set(saved);
        this.unknown = unkSaved;
        if (nodes.count >= this.maxNodes) return null;
        if (propagateCalls - budgetStart > this.maxProp) return null;
      }
      return null;
    }
    // No line enumerable within the cap: branch on the most-constrained
    // unknown cell of the most-known line.
    let best = -1;
    let bestScore = -1;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== -1) continue;
      const s = rowK[(i / w) | 0] + colK[i % w];
      if (s > bestScore) { bestScore = s; best = i; }
    }
    if (best === -1) return grid;
    for (const val of [1, 0]) {
      const saved = grid.slice();
      const unkSaved = this.unknown;
      grid[best] = val;
      this.unknown--;
      const r = this.dfs(nodes, budgetStart, (best / w) | 0, best % w);
      if (r) return r;
      this.grid.set(saved);
      this.unknown = unkSaved;
      if (nodes.count >= this.maxNodes) return null;
    }
    return null;
  }

  solve() {
    const startCalls = propagateCalls;
    this.budgetStart = startCalls;
    const st = this.probe();
    if (st === 1) return { grid: this.grid, solved: true, calls: propagateCalls - startCalls };
    if (st === -1) return { grid: this.grid, solved: false, calls: propagateCalls - startCalls };
    const nodes = { count: 0 };
    const r = this.dfs(nodes, startCalls);
    if (r) return { grid: r, solved: true, calls: propagateCalls - startCalls, nodes: nodes.count };
    return { grid: this.grid, solved: false, calls: propagateCalls - startCalls, nodes: nodes.count };
  }
}

function gridText(p, grid) {
  const out = [];
  for (let y = 0; y < p.h; y++) {
    let row = '';
    for (let x = 0; x < p.w; x++) row += grid[y * p.w + x] === 1 ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

for (const id of readdirSync(INPUT_DIR).sort()) {
  const p = parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
  const solver = new Solver(p);
  const { grid, solved } = solver.solve();
  // Fallback: an unsolved grid is still written in the required format
  // (unknown cells as '.'), so the instance is answered, even if it scores 0.
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), gridText(p, grid));
}

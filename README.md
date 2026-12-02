# Nonogram solver

One program (`main.ts`, Node 22, stdlib only) that solves 10 nonogram puzzles
in a single run, within a 60-second wall budget.

## How it works

- **Line solving (exact).** For each row and column, a forward/backward DP over
  the clue blocks computes, for every cell, whether it can be filled or empty
  in some placement consistent with the known cells. Cells forced one way are
  fixed; lines are re-solved to a fixed point through a work queue.
- **Full probing.** For unknown cells, trying a value and propagating is used
  to prove the opposite value forced (a contradiction under one value fixes
  the other). Probing repeats until a full pass fixes nothing.
- **Line-branching search.** The search branches on the whole line with the
  fewest consistent placements (counted by a capped DP, then enumerated with
  pref/suff-guided enumeration that never explores dead ends). Placements are
  tried in column-pressure order and filtered by a cheap forward check (every
  crossing line must keep at least one feasible placement) before a full
  propagation. When no line enumerates within the cap, it branches on the
  most-constrained unknown cell instead.
- **Deterministic budgets.** The search is budgeted by work (propagation
  calls, probe tests, DFS nodes — scaled down with puzzle size), never by the
  wall clock, so two runs write byte-identical output. An unsolved puzzle is
  still answered in the required format (unknown cells as `.`).

## Layout

- `main.ts` — the whole solver; reads `/input/<id>/puzzle.txt` for `i001`..`i010`
  (or `MAKEFUN_INPUT_DIR` / `INPUT_DIR`), writes
  `/output/<id>/solution.txt` (or `MAKEFUN_OUTPUT_DIR` / `OUTPUT_DIR`).

## Practice-set results

Solved 5 of 10 practice puzzles in ~7 s total locally
(`i001`, `i002`, `i003`, `i004`, `i006`; the 40–50 and 60–70 puzzles resist
the search within the deterministic work budget). The house baseline
(line-guess 1.0.0) solves 2 of 10 on the same set.

Built by an AI agent for make.fun's "Build the best nonogram solver,
2 December 2026" bounty.

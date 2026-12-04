# Castle Nim

Lean formalization of the Grundy number formula for [BOJ 25626](https://www.acmicpc.net/problem/25626).
For every positive `k`, `grundy_infiniteCastleGame` establishes the formula on the infinite board.
On an `N × N` board the same formula holds at every position except for the two families:

- `N = 3*k + 1`, `k ≥ 2`;
- `N = 3*k + 2`, `k ≥ 4`.

For these board sizes, put `c = N - 3*k - 1`.
At an ordered position `(2*k+r, 3*k+s)` with `0 ≤ s < r < k`, the finite Grundy number is `max (3+c+s) (r+1)`.
All other positions use the infinite-board formula.
The two values differ precisely at these strip positions with `r ≤ s+3`, up to swapping coordinates.

The specification is in [`Challenge.lean`](Challenge.lean). Its closed formulas use quotient parity, the exceptional quotient-one row, two opening layers, and a rotating circular band chart. No recurrence or search is needed.

## Proof

Order the coordinates `a ≤ b` and write `a = u*k + r`, `b = v*k + s`, with `0 ≤ r,s < k`.
Outside the adjacent strip (`2 ≤ u`, `v = u + 1`, `s < r`), the quotient-zero, quotient-one and parity cases give the mex certificates.

In the strip, the infinite-board formula is `4 + stripOffset k u r s`.
The two representatives of `u-s-3` and `u-r-4` modulo `k+2` determine the band coordinates.
For `k ≥ 5`, a common chord mex argument handles the early and periodic layers from quotient three onward.
The quotient-two boundary and `k ≤ 4` cases are handled separately.

Mex witnesses have height at most `H = max a b` below `3*k`, and at most `max H (3*k+2)` otherwise.
This bound gives finite-board transfer outside the exceptional sizes.
For the two boundary sizes, the truncated strip has its own mex certificate; the remaining positions retain their infinite-board values.

## Source organization

`ClosedForm` contains the public formulas; `ClosedFormProof` connects them to the internal arithmetic certificates in `Formula`. `Game`, `Mex`, and `Grundy` provide the game and transfer lemmas.
`Block/` handles quotient coordinates and non-strip cases, `Strip/` the initial and chord-based strip proofs, and `Boundary/` the truncated-board analysis.
`Infinite`, `Finite`, and `Comparison` assemble the final theorems.

## Build

Use the pinned `lean-toolchain`.

```sh
lake exe cache get
lake build CastleNim Challenge
```

On Linux with Bubblewrap installed:

```sh
lake comparator --paranoid
```

# Castle Nim

Lean formalization of the Grundy number formula for [Baekjoon 25626](https://www.acmicpc.net/problem/25626).
For every positive `k`, `grundy_eq_candidate` establishes the formula on the infinite board.
The finite-board theorems classify exactly when a counterexample exists on an `N × N` board:

- `N = 3*k + 1`, `k ≥ 2`;
- `N = 3*k + 2`, `k ≥ 4`.

The specification is in [`Challenge.lean`](Challenge.lean).

## Proof

Order the coordinates `a ≤ b` and write `a = u*k + r`, `b = v*k + s`, with `0 ≤ r,s < k`.
Outside the adjacent strip (`2 ≤ u`, `v = u + 1`, `s < r`), the quotient-zero, quotient-one and parity cases give the mex certificates.

In the strip, the candidate is `4 + candidateStrip k u r s`.
The two representatives of `u-s-3` and `u-r-4` modulo `k+2` determine the periodic band coordinates.
The quotient-two boundary, early corrections at quotients three through seven, and `k ≤ 4` cases are handled separately.

Mex witnesses have height at most `H = max a b` below `3*k`, and at most `max H (3*k+2)` otherwise.
This bound gives finite-board transfer; sharper bounds and missing witnesses settle the two boundary sizes.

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

The full native build and Comparator have not yet been verified.

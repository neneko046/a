# Castle Nim

Lean formalization of the Grundy number formula for [Baekjoon 25626](https://www.acmicpc.net/problem/25626), on infinite and finite boards.

## Results

- `grundy_infiniteCastleGame`: explicit Grundy formula for every positive step size.
- `grundy_finiteCastleGame`: explicit formula for every finite board, including exceptional board sizes.
- `grundy_finiteCastleGame_ne_grundy_infiniteCastleGame_iff`: pointwise characterization of discrepancies.
- The original agreement and existential discrepancy statements are retained under their updated names.

For an exceptional board of size `N = 3*k+1+c`, with `c = 0` or `1` and the original exceptional-family bounds, the strip positions `(2*k+r, 3*k+s)` with `s < r < k` have corrected value `max (3+c+s) (r+1)`. All remaining positions use the infinite-board formula. The discrepancy criterion is `s < r ≤ s+3` on this strip, up to swapping coordinates.

The adjacent-strip proof uses a common chord/band mex theorem for the early and periodic layers. The finite formula lives in `CastleNim/Formula/Finite.lean`, independently of its correctness proof.

## Build

Use the pinned `lean-toolchain`.

```sh
lake exe cache get
lake build CastleNim Challenge
lake comparator --paranoid
```

The standalone five-goal specification is in [Challenge.lean](Challenge.lean). The Comparator uses `CastleNim.Correctness.Comparison` as its solution module and the original permitted axioms.

## Validation status

The arithmetic proof groups were checked with the bundled WASM Lean environment in the preceding research. This branch is a draft integration for native Lean and Comparator validation. The complete native build and library-facing extensions have not yet been certified.

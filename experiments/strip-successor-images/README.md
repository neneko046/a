# Stationary strip successor-image experiment

Based on 157301c. Adds `CastleNim.Strip.Image` and `CastleNim.Strip.RidgeImage` without changing existing proof modules or the challenge.

Checked with Leanlab WASM (Lean 4.36.0), Node 24.11.1; the original verification logs are included here. With the native toolchain, check using:

```sh
lake build CastleNim.Strip.RidgeImage
python3 experiments/strip-successor-images/test_images.py
```

Scope: exact stationary row and column images, exact union of successor images, compact ridge image and its mex. This does not replace the full stationary/early-layer mex proof. The full project and comparator were not rerun locally.

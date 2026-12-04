# Initial strip layer successor image

Experimental theorem candidate, not yet formally checked. The original proof is unchanged. For k>=5 and 0<=s<r<k, the exact successor image is the interval below Initial.value r s, plus k+3 if s=0, k+2 if s<=1 and r>=2, and the interval [s+1,max(r,9)] if s>=5. The same image is attained within the existing height cap 3*k+max(s,2).

The Python model checked 85,310 source positions, 20,647,300 legal moves and 3,440,095 distinct source/label pairs for k=5..80; both full and bounded images matched. The small cases k=2..4 also passed the bounded-image equality check. These are finite checks, not a proof.

The local Node.js 22.16.0 runtime rejected the Lean WASM module (111343 exports exceeds limit 100000). The native GitHub build must check the new candidate; do not treat it as verified until that succeeds. The extra module is imported by CastleNim.lean solely on this experimental branch so CI checks it. No original theorem or formula is changed.

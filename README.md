# Uniform proper Euler magic matrices at powers of three

[Public archival release v1.0.0](https://github.com/Bome2017/euler-magic-powers-of-three-uniform/releases/tag/v1.0.0) · 2026-12-11 (UTC) · [File checksums](SHA256SUMS)

Sanjit Singh Mehat · Independent Researcher

This is a formal proof and a [short note](NOTE.md). For each natural number k ≥ 2, `EulerAudit.uniformEuler` gives a proper integer Euler magic matrix of order 3^k. [Separation](audit/Separation.lean) proves distinct products. [TensorBridge](audit/TensorBridge.lean) supplies the hypothesis of the pinned [tensor reduction](https://arxiv.org/abs/2609.05530v1). Its axiom guard expects only propext, Classical.choice and Quot.sound.

## Formal statement

In namespace `EulerAudit`, with the pinned tensor paper namespace open, the declaration in [TensorBridge.lean](audit/TensorBridge.lean) is

```lean
theorem uniformEuler {k : ℕ} (hk : 2 ≤ k) :
    ∃ (M : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) ℤ) (γ : ℤ), IsEulerMagic M γ ∧ IsProper M
```

Here `IsEulerMagic` requires a nonzero scalar, the row Gram identity and both magic diagonals. `IsProper` is injectivity of the squared entry over row–column index pairs. The hypotheses place no unproved condition on the k factors. The [pinned tensor reduction](https://github.com/google-deepmind/formal-papers-2026/blob/18792c65c1a00793f457747d168fb4eef3dd5513/arxiv/2609.05530/Papers/arxiv_2609_05530/PropernessAndNine.lean) is a theorem imported by the proof. `uniformProducts` applies the one-parameter quaternion separation, and `TensorBridge` turns its injectivity into the upstream matrix-entry statement. This yields 9, 27, 81 and every subsequent power of three. Order three is outside its scope.

The mixed-orders extension treats the squared entries of a proper Euler magic seed of order m with nonzero entries. It proves existence at order m·3^k for k ≥ 2. [Mixed-order proof and theorem statements](https://github.com/Bome2017/euler-magic-mixed-orders)

## Reproduce

Use Git, Bash, Elan, the project-selected Lean 4.36.0 toolchain and sufficient space for Mathlib. Start in a disposable copy with the checksums already verified. Access to the upstream sources and cached dependencies may require the network. Preserve the manifest.

~~~sh
here=$PWD
git clone --filter=blob:none --no-checkout https://github.com/google-deepmind/formal-papers-2026.git upstream
git -C upstream checkout --detach 18792c65c1a00793f457747d168fb4eef3dd5513
p="$here/upstream/arxiv/2609.05530"
for f in lakefile.toml lake-manifest.json lean-toolchain; do cmp "upstream-pin/$f" "$p/$f" || exit 1; done
(cd "$p" && lake exe cache get && lake build +Papers.arxiv_2609_05530.PropernessAndNine)
bash audit/verify.sh "$p"
~~~

The supplementary finite calculation uses Python 3.13.2 and SymPy. In a fresh virtual environment run `python3 -m pip install -r requirements.txt` and `python3 -I check.py`. Expect 9, 81 and 729 distinct products. The universal statement comes from the Lean proof.

See [provenance](PROVENANCE.md), [AI assistance](AI_USE.md) and [rights](RIGHTS.md).

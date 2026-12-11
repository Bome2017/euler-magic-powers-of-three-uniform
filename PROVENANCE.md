# Source and verification

Sanjit Singh Mehat's proof uses the explicit one-parameter quaternion family in [Separation.lean](audit/Separation.lean). It discharges the distinct-products hypothesis of the tensor reduction for natural k ≥ 2 in [TensorBridge.lean](audit/TensorBridge.lean). Both sources date from December 6, 2026. The [written note](NOTE.md) gives the mathematical argument. [Public proof package](https://github.com/Bome2017/euler-magic-powers-of-three-uniform)

| Source | SHA-256 |
|---|---|
| `audit/Separation.lean` | `0b0f2b7e76c0a57e0fbc67cd176bbce9e57a9c4ca7011a2fb1462e5d7707c22f` |
| `audit/TensorBridge.lean` | `8c459dba1951d0b08397eb205891d6090cb4c99e46555f535fbf224ee085278a` |

The build uses Google DeepMind's formalization of the tensor paper at commit `18792c65c1a00793f457747d168fb4eef3dd5513`. This repository includes its three build configuration files as reference pins. [Upstream tensor project](https://github.com/google-deepmind/formal-papers-2026/tree/18792c65c1a00793f457747d168fb4eef3dd5513/arxiv/2609.05530)

The kernel replay compiled both modules against the pinned upstream modules and cached dependencies. The guard in `TensorBridge.lean` checks that the transitive axioms of `EulerAudit.uniformEuler` are exactly `propext`, `Classical.choice` and `Quot.sound`. [Kernel replay record](kernel-replay.log)

Mehat's tensor reduction and The Omega Institute's earlier work on distinct products are antecedents of the existence result. The present proof gives one-parameter separation using the quaternion slice R(t,1,2,3). [Tensor paper](https://arxiv.org/abs/2609.05530v1) · [The Omega Institute’s distinct-products proof](https://github.com/the-omega-institute/trureturing/pull/30069)

# Lean formalization of the two principal theorems

The exact theorem statements corresponding to [Theorems 1.2 and 1.3](../paper.pdf) are independently compared in two groups:

| Paper theorem | Challenge | Closed solution |
|---|---|---|
| 1.2 (classification and period limit) | [Classification](Challenges/Classification.lean) | [Classification](Solutions/Classification.lean) |
| 1.3 (stability and sharpness) | [Stability](Challenges/Stability.lean) | [Stability](Solutions/Stability.lean) |

Both proofs use the corresponding part of [the joint proof](Solutions/GridComplete.lean). They require only `propext`, `Classical.choice`, and `Quot.sound`. Challenge placeholders are intentional and are not part of the Solution dependency graph.

Independent local verification on 30 December 2026 started from the frozen sources with no previous project compilation results. Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) rebuilt both exact targets, confirmed structural equality of the complete statement types and dependencies, and replayed the main proof modules. The independent Con-Ron checker (authenticated binary SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de`) accepted 70,597 declarations in each exact target export with `--verified`. This is local verification, not the protected official workflow or registry acceptance.

To reproduce the Lean build, install the pinned toolchain and dependencies in this directory, then run:

```sh
lake build +Challenges.Classification:olean +Challenges.Stability:olean
lake build +Solutions.Classification:olean +Solutions.Stability:olean
sha256sum -c SHA256SUMS
```

See [official verification workflow](../.github/workflows/lean.yml), [metadata](formalization.yaml), and [license scope](../LICENSE-SCOPE.md). The licensed reused code is in [Brouwer](Solutions/Brouwer/NOTICE.md) and [Operators](Solutions/Operators/NOTICE.md). The two groups cover the original paper's theorem statements, not every separately named auxiliary proposition.

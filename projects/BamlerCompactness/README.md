[GAT Stacks Lean](../../README.md) · [Heat flow and monotonicity](../../ricci-flow/heat-flow-and-monotonicity/README.md) · [Declaration index](../../declarations.md)

# Metric flows and Bamler compactness

The [guide](../../ricci-flow/heat-flow-and-monotonicity/README.md) explains the distance between metric flows, subsequential limits and the recovery of lengths. This source selection contains the 140 modules cited by the Stacks readings on metric flows and their 1,409 additional local imports. The original Lean namespaces and directory structure are preserved.

For two complete Lean formalizations, see [compactness of the controlled class](https://ricciflow.org/threetheorems/lean-proofs/complete.html#bamler-class) and its [application to pointed super Ricci flows](https://ricciflow.org/threetheorems/lean-proofs/complete.html#bamler-smooth). Bennett Chow formalized these results of Richard Bamler with code by Peng Lu and Ayush Khaitan and [adaptations from DifferentialGeometry](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/b6fdeb9677b592ace8ab6b5326919875d6039758/projects/BamlerCompactness#credits). The smooth application retains a prescribed finite set of observation times.

## Earlier work

The [adaptation record](NOTICE) pairs proofs in this edition with the original DifferentialGeometry declarations and describes the changes. Ayush Khaitan and Bennett Chow contributed the [continuity argument for closed time slices](lean/RicciFlow/Bamler/MetricFlow/ClosedSliceContinuity.lean).

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/fd2f07fba4c6c102ba626c59153ad98da8f0d442/NOTICE) · [Related work](../CREDITS.md#heat-flow-and-metric-limits) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Credits

Bennett Chow, Peng Lu and Ayush Khaitan contributed Lean code. The headers identify the authors and any Codex or Claude assistance for each file. The mathematical source is Richard H. Bamler, [*Compactness Theory of the Space of Super Ricci Flows*](https://arxiv.org/abs/2008.09298v2), especially §§5, 7 and 8. The guides distinguish the published, preprint and qualified statements.

The [NOTICE](NOTICE) identifies 51 files with adaptations from [DifferentialGeometry](https://github.com/qinz1yang/differential-geometry/tree/fd2f07fba4c6c102ba626c59153ad98da8f0d442), the original declarations and the changes. Its [citation file](https://github.com/qinz1yang/differential-geometry/blob/fd2f07fba4c6c102ba626c59153ad98da8f0d442/CITATION.cff) credits Yuan Liao, Ziyang Qin, Jui-Hui Chung, Ayush Khaitan, Zhengyang Zhang, Hongzhou Lin, Zijian Zhang, Ligeng Zhu, Peng Lu and Bennett Chow. The [Apache 2.0 license](LICENSES/Apache-2.0.txt) accompanies that work. See the copyright and license statements in the individual files.

We also thank the contributors to [Lean](https://github.com/leanprover/lean4), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c55e6e786f49471c72fbddbec5415808896aec1e), Batteries, Aesop, Qq, ProofWidgets, Plausible, LeanSearchClient, ImportGraph and Cli. The [manifest](lean/lake-manifest.json) gives each repository and revision.

## Verify locally

Use Git and elan with the pinned toolchain (Lean 4.35.0-rc3). To check the source hashes and build the triangle inequality, run the following commands in a fresh directory.

```sh
git clone https://github.com/bennett-chow/GAT-Stacks-Lean.git
cd GAT-Stacks-Lean
git checkout --detach 11dc2fca2459837a8d0c3ee76b85ae8939c61541
cd projects/BamlerCompactness
shasum -a 256 -c SHA256SUMS
cd lean
lake exe cache get
lake --wfail build RicciFlow.Bamler.MetricFlow.PairIntrinsicTriangle
```

Choose explicit module targets. The full project's umbrella module is outside this selection. To build the modules for the [twenty declarations](../../declarations.md), use the following command in the same `lean` directory.

```sh
lake --wfail build \
  RicciFlow.Bamler.Compactness.Compactness \
  RicciFlow.Bamler.MetricFlow.Intrinsic \
  RicciFlow.Bamler.MetricFlow.IntrinsicEmptyFuture \
  RicciFlow.Bamler.MetricFlow.IntrinsicLimit \
  RicciFlow.Bamler.MetricFlow.PairCompactness \
  RicciFlow.Bamler.MetricFlow.PairFutureContinuousVaryingFull \
  RicciFlow.Bamler.MetricFlow.PairIntrinsicSeparation \
  RicciFlow.Bamler.MetricFlow.PairIntrinsicTriangle \
  RicciFlow.Bamler.MetricFlow.PairMeanDistanceConvergence \
  RicciFlow.Bamler.MetricFlow.PairSingletonTerminal \
  RicciFlow.Bamler.MetricFlow.PairSingletonTerminalExtension \
  RicciFlow.Bamler.MetricFlow.PairSingletonTerminalGreatest \
  RicciFlow.Bamler.MetricFlow.PairVaryingTimewiseUniqueness \
  RicciFlow.Bamler.MetricFlow.SuperRicciFlowCompactnessUnconditional
```

## What the records cover

The [distance](records/bamler-distance-checks.json), [compactness](records/bamler-compactness-checks.json) and [length](records/bamler-length-checks.json) records reproduce the earlier Stacks reports for the cited revision `cbb3de430b3dbce99ad30787559181faf5963a0c`. The distance report also includes the separate Stacks calculation `FiniteBridges`. The repository field in the records identifies the original project. Use the public checkout above to obtain the code.

[SHA256SUMS](SHA256SUMS) covers this publication copy. [Comment changes](COMMENT-CHANGES.tsv) lists the old and new hashes and affected lines wherever internal references were removed. Among the fourteen modules in the index, only `PairFutureContinuousVaryingFull.lean` differs from the file in its report, in comments on lines 16, 18 and 84. The historical checks apply to the original files. No new compilation is claimed for the publication copy.

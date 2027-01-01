[GAT Stacks Lean](../../README.md) · [Geometric Analysis](../../geometric-analysis/README.md) · [Source credits](../CREDITS.md)

# Heat-kernel tensors

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu, with code by Scott Armstrong

Moving the pole of the heat kernel gives a curve of probability measures. The source computes its infinitesimal Wasserstein speed under the stated regularity hypotheses. The stochastic transport application remains separate.

[Read the Lean source](RicciFlow/HeatTensors/RicciWassersteinSpeed.lean)

## Earlier work

The probability library includes Scott Armstrong’s [Kolmogorov moment bounds](RicciFlow/Probability/MarkovProcess/Kernel/KolmogorovMoments.lean) from [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess/tree/666cda029098a1106914fc9fa7abd1727573284a).

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#heat-flow-and-metric-limits) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.

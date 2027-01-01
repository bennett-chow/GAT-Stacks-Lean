[GAT Stacks Lean](../../README.md) · [Ricci Flow](../README.md) · [Heat flow and monotonicity in Stacks](https://ricciflow.org/sitemap/#flow-heat) · [Acknowledgments](https://ricciflow.org/acknowledgments/#flow)

# Heat flow and monotonicity

A particle placed at a point at time $t$ determines a probability distribution on each earlier slice. When two spaces have different underlying points, we can still compare these distributions by putting the two earlier slices in one metric space.

**Selected results formalized in Lean**

Bennett Chow, with code by Peng Lu and Ayush Khaitan and adaptations from [DifferentialGeometry](../../projects/BamlerCompactness/README.md#credits)

The results below compare metric flows and describe limits under concentration and compactness hypotheses. The application to a given geometric flow must supply those hypotheses.

[GitHub repository](../../projects/BamlerCompactness/README.md) · [Paper](https://arxiv.org/abs/2008.09298v2) · [Results in Lean](../../declarations.md) · [Proof guide](#the-distance-between-metric-flows) · [Verify locally](../../projects/BamlerCompactness/README.md#verify-locally)

[Hamilton’s matrix inequality](../theorems.md#matrix-estimate) · [Stationary entropy](../theorems.md#entropy-equality) · [Reduced volume](../theorems.md#reduced-monotonicity) · [Noncollapsing](../theorems.md#volume-control) · [Peng Lu’s formalization of Perelman’s pseudolocality theorem](../../projects/Pseudolocality/README.md)

## The distance between metric flows

The $\mathbb F$-distance allows a small exceptional set of times. Choose a set $J$ of times that neither comparison may discard. With the same $J$, two comparisons can be joined along their common middle flow. Distance zero means there is a measure-preserving isometry respecting the kernels on a common set of full measure containing $J$.

- [Equality at zero distance](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/PairIntrinsicSeparation.lean#L50-L52)
- [The triangle inequality](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/PairIntrinsicTriangle.lean#L35-L45)
- [Keeping any other protected dates](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/PairSingletonTerminal.lean#L430-L454)

### What does a terminal point tell us?

If the last slice at $t_0$ is a single point, $H$-concentration bounds the variance at time $t<t_0$ by $H(t_0-t)$. Indeed, take both later points equal to that single point. Without concentration a two-point past can keep positive variance right up to $t_0$.

- [The variance bound at a singleton](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/PairSingletonTerminalExtension.lean#L56-L65)
- [A two-point past with no variance limit to zero](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/PairSingletonTerminalExtension.lean#L522-L575)
- [A terminal point with persistent variance](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/PairSingletonTerminalExtension.lean#L581-L588)

Adding a terminal point and preserving concentration are different questions. For the latter result the earlier marks must have variance tending to zero at the endpoint.

- [Extending by a terminal point](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/PairSingletonTerminalGreatest.lean#L45-L54)
- [Preserving concentration at the last time](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/PairSingletonTerminalGreatest.lean#L59-L68)
- [Preserving the distance under extension](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/PairSingletonTerminalGreatest.lean#L74-L80)

## Compactness

For two complete Lean formalizations, see [compactness of the controlled class](https://ricciflow.org/threetheorems/lean-proofs/complete.html#bamler-class) and its [application to pointed super Ricci flows](https://ricciflow.org/threetheorems/lean-proofs/complete.html#bamler-smooth). Bennett Chow formalized these results of Richard Bamler with code by Peng Lu and Ayush Khaitan and [adaptations from DifferentialGeometry](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/b6fdeb9677b592ace8ab6b5326919875d6039758/projects/BamlerCompactness#credits). The smooth application retains a prescribed finite set of observation times.

The first compactness theorem controls measured slices. To compare flows at several times one must also keep the kernels relating those slices. For pointed super Ricci flows, the heat kernel gives the mark. For general conjugate densities the theorem asks for a variance bound at the left endpoint.

- [Compactness of measured slices](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/Compactness/Compactness.lean#L68-L72)
- [Compactness of the controlled class](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/PairCompactness.lean#L57-L62)
- [Pointed super Ricci flows](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/SuperRicciFlowCompactnessUnconditional.lean#L389-L404)
- [General conjugate densities](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/SuperRicciFlowCompactnessUnconditional.lean#L291-L318)

### Which observations survive?

The mean pair distance can detect a change at a single retained time. One theorem keeps every observation along the chosen subsequence. The future-continuous representative instead uses continuity times and retains an attained top time even when the mean distance jumps there. In the uniqueness statements the competing limits use the same subsequence.

- [Detect a protected observation by its mean distance](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/PairMeanDistanceConvergence.lean#L17-L48)
- [A limit retaining every observation](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/PairVaryingTimewiseUniqueness.lean#L35-L77)
- [The future-continuous limit](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/PairFutureContinuousVaryingFull.lean#L204-L285)

## Length spaces

A metric space is a length space when distances can be approximated by lengths of curves. In the midpoint argument a point on a **later nonempty slice** supplies the heat kernel. A later date alone does not give that point. The example with an empty future separates the hypotheses. With full support and a common concentration bound, the length property on dense dates yields it at almost every time under the stated interval hypotheses.

- [Approximating a midpoint](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/Intrinsic.lean#L158)
- [The last nonempty slice](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/IntrinsicEmptyFuture.lean#L215)
- [Dense dates](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/Intrinsic.lean#L247)
- [Limits of length spaces](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/11dc2fca2459837a8d0c3ee76b85ae8939c61541/projects/BamlerCompactness/lean/RicciFlow/Bamler/MetricFlow/IntrinsicLimit.lean#L586)

The statements and qualifications follow Richard H. Bamler, [*Compactness Theory of the Space of Super Ricci Flows*](https://arxiv.org/pdf/2008.09298v2), §§5, 7 and 8, and the individual formal declarations. In the preprint source `synthflow31-arxiv-2.tex` see `Thm_F_compact` and `Thm_alm_alw_intrinsic`. See the [project records](../../projects/BamlerCompactness/README.md#what-the-records-cover) for the versions checked.

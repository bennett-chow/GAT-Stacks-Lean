[GAT Stacks Lean](../../README.md) · [Ricci Flow](../../ricci-flow/README.md) · [Source credits](../CREDITS.md)

# Perelman pseudolocality

**Complete Lean formalization**

Peng Lu formalized the theorem with assistance from Codex. Bennett Chow contributed supporting code for distance cutoffs and their initial gradient estimates.

[GitHub repository](./) · [Paper](https://arxiv.org/abs/math/0211159) · [Theorem in Lean](RicciFlow/Pseudolocality/Theorems/Complete.lean#L34) · [Proof guide](#proof-guide) · [Verify locally](#verify-locally)

A ball with an initial lower bound on scalar curvature and an almost Euclidean isoperimetric inequality has short-time curvature control on a smaller moving ball. The complete case assumes a uniform curvature bound on the time interval. On a closed manifold, compactness supplies this bound.

[The theorem in Stacks](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/#source-pseudolocality) · [Central Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-pseudolocality)

## Four forms of the estimate

Fix $n\ge 2$ and $a>0$. Choose $0<\delta<1$ and $0<e\le 1$ depending only on $n$ and $a$. On a connected manifold take a Ricci flow for $0\le t\le (\varepsilon r)^2$, where $r>0$ and $0<\varepsilon\le e$. Assume $R\ge -r^{-2}$ on the initial ball of radius $r$ about $p$. For each regular domain there, the $n$th power of the boundary area is at least $1-\delta$ times the corresponding Euclidean quantity at the same volume.

For $0<t\le (\varepsilon r)^2$ and $d_{g(t)}(p,x)<er$, the estimate is

$$
|\mathrm{Rm}|(x,t)\le \frac{a}{t}+\frac{1}{(er)^2}.
$$

The second form gives $|\mathrm{Rm}|(x,t)\le a/t$ with a possibly smaller choice of constants. Each entry below opens the corresponding Lean proof.

| Flow | Estimate with spatial term | Estimate with only the time term |
| --- | --- | --- |
| Closed | [closed_pseudolocality](RicciFlow/Pseudolocality/Theorems/Closed.lean#L39) | [closed_pure_pseudolocality](RicciFlow/Pseudolocality/Theorems/Closed.lean#L43) |
| Complete with bounded curvature | [complete_pseudolocality](RicciFlow/Pseudolocality/Theorems/Complete.lean#L34) | [complete_pure_pseudolocality](RicciFlow/Pseudolocality/Theorems/Complete.lean#L38) |

All four declarations belong to `RicciFlow.Pseudolocality`. Read the [hypotheses and bounds](RicciFlow/Pseudolocality/Theorems/Statements.lean#L37-L123) and the [isoperimetric condition](RicciFlow/Geometry/Comparison/Isoperimetry/Local.lean#L43). Completeness is required on every slice in the second row. The curvature bound there can depend on the flow.

## Proof guide

Grigori Perelman proved the pseudolocality theorem in [The entropy formula for the Ricci flow and its geometric applications, Theorem 10.1](https://arxiv.org/abs/math/0211159). For the complete bounded-curvature formulation see Bennett Chow and coauthors, *The Ricci Flow: Techniques and Applications*, Part III, Chapter 21, Theorem 21.2.

The argument selects a point of excessive curvature and follows the conjugate heat kernel back to the initial slice. The resulting entropy estimate conflicts with the initial isoperimetric inequality. The [complete case](RicciFlow/Pseudolocality/Theorems/CompleteNormalized.lean#L86) uses a kernel based at the selected point. In the [closed case](RicciFlow/Pseudolocality/Theorems/Closed.lean#L22-L30) the proof constructs the kernel and proves its rescaling law.

For the second estimate, start with $a/2$ in place of $a$. Shorten the time interval until $1/(er)^2\le a/(2t)$, keeping the smaller moving ball inside the first. [See the calculation in Lean](RicciFlow/Pseudolocality/Theorems/PureCurvature.lean#L44).

## Verify locally

From the root of a checkout of this repository, with the recorded Lean toolchain installed, run

```sh
cd projects/Pseudolocality
shasum -a 256 -c SHA256SUMS
lake --wfail build
```

To inspect the four named results, save the following in a temporary Lean file and run `lake env lean` on that file from the project directory after the build.

```lean
import RicciFlow.Pseudolocality.Theorems.Closed
import RicciFlow.Pseudolocality.Theorems.Complete

#print axioms RicciFlow.Pseudolocality.closed_pseudolocality
#print axioms RicciFlow.Pseudolocality.closed_pure_pseudolocality
#print axioms RicciFlow.Pseudolocality.complete_pseudolocality
#print axioms RicciFlow.Pseudolocality.complete_pure_pseudolocality
```

The implementation report of 18 October 2026 records successful builds and type and axiom checks covering these results. Across the checked declarations it reports only `propext`, `Classical.choice` and `Quot.sound`. These are the implementer’s recorded checks. The public edition preserves all 1,707 Lean files with one documented change to a comment.

## Earlier work

Peng Lu supplied the four proofs. Supporting code by Bennett Chow includes the [weak distance cutoff](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/28cfedce5ecc780c5c69b1885b94e5cbab6afc45/projects/Pseudolocality/RicciFlow/Pseudolocality/Cutoff/WeakDistance.lean#L136) and its [initial gradient estimate](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/28cfedce5ecc780c5c69b1885b94e5cbab6afc45/projects/Pseudolocality/RicciFlow/Pseudolocality/Cutoff/InitialGradient.lean#L101). The project uses the time-dependent heat kernel developed by Peng Lu with supporting work from Bennett Chow and the RicciFlow contributors. We thank the DifferentialGeometry, Lean and Mathlib communities and maintainers.

This edition draws on the DifferentialGeometry contributors’ work on [calculus for scalar operators](RicciFlow/Analysis/Elliptic/GradientOscillation.lean#L7).

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#heat-flow-and-metric-limits) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.

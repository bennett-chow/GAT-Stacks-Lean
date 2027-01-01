# GAT Stacks · Lean formalizations

Browse [complete Lean formalizations](https://ricciflow.org/threetheorems/lean-proofs/complete.html), follow [calculations from readings and figures](readings/README.md), find a result by subject or [look up a Lean declaration](declarations.md). The [directory of The Geometry, Analysis, and Topology Stacks Project](https://ricciflow.org/sitemap/) leads to the mathematical readings.

[Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/) · [Who contributed which code?](projects/CREDITS.md) · [Suggest a correction](https://github.com/bennett-chow/GAT-Stacks-Lean/issues)

We value generous attribution. Each project gives credit for the mathematics, its formalization and the earlier code we build on. We are grateful to everyone who helps us trace and correct these credits.

## [Complex Geometry](complex-geometry/README.md)

On a Kähler manifold the curvature of the anticanonical line bundle recovers the Ricci form. [Read the connection calculation](projects/Anticanonical/README.md).

## [Discrete Conformal Geometry](discrete-conformal-geometry/README.md)

[Lengths and angles](discrete-conformal-geometry/results.md) · The cosine law, circumradius, Heron’s area formula and hyperbolic distance.

## [Gauge Theory](gauge-theory/README.md)

The intersection form of a smooth four-manifold constrains the elliptic operators it can carry. [Lean sources](gauge-theory/README.md#lean-sources).

The [spinᶜ Dirac index](gauge-theory/README.md#spinᶜ-dirac-index) relates the dimension difference of two kernels to the intersection form of an oriented four-manifold.

## [Geometric Analysis](geometric-analysis/README.md)

The distribution of energy gives a way to estimate the size of a singular set. [Lean sources](geometric-analysis/README.md#lean-sources).

How can a local curvature integral count a global topological invariant? Follow the [Euler and signature formulas](geometric-analysis/README.md) from a closed four-manifold to a boundary or an end.

## [Kähler–Ricci Flow](kahler-ricci-flow/README.md)

As the metric degenerates, one needs to compare the distances measured on the two sides of the singular time. [Lean sources](kahler-ricci-flow/README.md#lean-sources).

### The heat equation proof in the Ricci-flat case

If the initial Ricci form is exact, the Kähler class stays fixed. [The Calabi–Yau theorem by Kähler–Ricci flow](kahler-ricci-flow/README.md#the-heat-equation-proof-in-the-ricci-flat-case) identifies the unique Ricci-flat metric in that class on a compact connected Kähler manifold of positive complex dimension.

## [Lower-Dimensional Geometric Topology](lower-dimensional-geometric-topology/README.md)

A topological manifold need not come equipped with a smooth structure. The dimension matters to the existence question.

## [Minimal Submanifolds](minimal-submanifolds/README.md)

A least-area disk spanning a simple closed curve could have two sheets passing through one point. Which hypotheses rule this out?

## [Ricci Flow](ricci-flow/README.md)

Bounds for heat kernels help compare different times along a flow. Compactness then allows a sequence of flows to approach a singular limit. [Lean sources](ricci-flow/README.md#lean-sources).

Ricci curvature determines how the metric changes. Start with [short-time existence](ricci-flow/README.md#basic-theory-of-ricci-flow), or follow an example.

### [Surfaces](ricci-flow/surfaces/README.md)

The integral of scalar curvature determines the rate of area loss. [Evolution of area under Ricci flow](ricci-flow/surfaces/README.md#evolution-of-area) leads to the lifetime question and [estimates for positive curvature](ricci-flow/surfaces/README.md#approach-to-round-curvature).

### [Three-manifolds](ricci-flow/three-manifolds/README.md)

[Hamilton’s theorem](ricci-flow/three-manifolds/README.md#hamiltons-three-manifold-theorem) produces a metric of constant positive sectional curvature from one of positive Ricci curvature.

### [Heat flow and monotonicity](ricci-flow/heat-flow-and-monotonicity/README.md)

How can flows converge if a limit has singularities? Compare probability measures on earlier time slices. See [the distance between metric flows](ricci-flow/heat-flow-and-monotonicity/README.md#the-distance-between-metric-flows) and the [public Lean project](projects/BamlerCompactness/README.md).

## [Ricci Solitons](ricci-solitons/README.md)

The volume of large balls detects the geometry of a noncompact soliton far from its center.

## [Riemannian Geometry](riemannian-geometry/README.md)

Curvature bounds control both global topology and the size of singular sets in limits.

---

The subject guides link to the original projects and pinned sources. [Source credits and editions](projects/CREDITS.md) identify contributors and reused code. Each project retains its own imports, versions, credits and terms. See [how we publish a formalization](CONTRIBUTING.md).

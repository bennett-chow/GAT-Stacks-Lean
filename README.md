# GAT Stacks · Lean formalizations

This repository brings together Lean formalizations used in [The Geometry, Analysis, and Topology Stacks Project](https://ricciflow.org/). The [Stacks directory](https://ricciflow.org/sitemap/) gives the mathematical reading order. The links below open the original Lean projects at the cited results.

## Kähler–Ricci Flow

### The heat equation proof in the Ricci-flat case

Let $g_0$ be a Kähler metric with exact Ricci form on a nonempty compact connected Kähler manifold of positive complex dimension. The Kähler–Ricci flow starting at $g_0$ exists for all positive time and converges smoothly to the unique Ricci-flat Kähler metric in the initial Kähler class.

**Complete Lean formalization of the Calabi–Yau theorem with exact Ricci form**

Bennett Chow formalized the proof by Bennett Chow and Yuan Liao. Peng Lu contributed results in analysis, heat equations and geometry.

[GitHub repository](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow) · [Paper](https://arxiv.org/abs/2611.12800) · [Theorem in Lean](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow/blob/a96e3d00238324dc94b911f120d7979ff71061b7/RicciFlow/Geometry/Flow/RicciFlow/ShermanWeinkoveAssembly.lean#L141-L144) · [Proof guide](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow#follow-the-argument) · [Verify locally](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow#build-and-inspect-the-proof)

## Ricci Flow

### Surfaces

**Evolution of area under Ricci flow**

Let $g(t)$ be an unnormalized Ricci flow on a closed surface $\Sigma$. Write $A(t)$ for its area and $R$ for its scalar curvature. The rate of change of area is the negative of the integral of $R$ over the surface. This integral stays constant, so

$$
A(t) = A(0) - t \int_{\Sigma} R(\cdot,0)\,d\mu_{g(0)}.
$$

[Ziyang Qin’s DifferentialGeometry library](https://github.com/qinz1yang/differential-geometry) · [Conservation of total scalar curvature in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionTwo/EquivariantRoundMetricNormalization.lean#L71-L74) · [Area formula in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionTwo/EquivariantRoundMetricNormalization.lean#L90-L94)

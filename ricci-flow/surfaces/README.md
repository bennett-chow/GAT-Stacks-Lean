[GAT Stacks Lean](../../README.md) · [Ricci Flow](../README.md) · [Surfaces in Stacks](https://ricciflow.org/sitemap/#flow-surfaces) · [Acknowledgments](https://ricciflow.org/acknowledgments/#geometry)

# Surfaces

On a surface, $\operatorname{Ric}=(R/2)g$, where $R$ is scalar curvature. Thus unnormalized Ricci flow satisfies $\partial_t g=-Rg$. At each point the metric changes by a scalar factor, which can vary from point to point.

[Uniformization of the simply connected cover](../theorems.md#three-models) uses complex analysis. The following curvature estimates concern the Ricci flow proof.

## The Hamilton–Chow convergence theorem

Let $g_0$ be a smooth metric on a closed connected oriented surface $\Sigma$, and let $r$ be its average scalar curvature. The area-normalized Ricci flow

$$
\partial_t g=(r-R)g,\qquad g(0)=g_0
$$

has a unique smooth solution for all $t\geq 0$. The metrics converge smoothly to a metric of constant Gaussian curvature $r/2$.

**Selected results formalized in Lean**

Ziyang Qin and the [DifferentialGeometry contributors](../checking.md#surfaces)

For positive initial curvature, the estimate below gives uniform convergence of the rescaled curvature to a constant. The written theorem also gives smooth convergence of the metrics and covers arbitrary initial curvature.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Results in Lean](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionTwo) · [Proof guide](#evolution-of-area) · [Verify locally](../checking.md#surfaces)

[Normalizing the flow](../theorems.md#normalized-clock)

For a given smooth normalized flow, the [Formal Papers Authors](../theorems.md#credits-paperlib) prove [scalar curvature estimates for all three signs of the average](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Geometry/GeometricFlow/SurfaceRicciFlow.lean#L717). When the average is positive, their lower bound can become more negative as time increases. Proving that the curvature eventually becomes positive takes another argument. PaperLib [assumes a convergence statement](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Geometry/GeometricFlow/SurfaceRicciFlow.lean#L859).

[Proof guide](../theorems.md#surface-bounds) · [Verify locally](../theorems.md#check-paperlib)

## Evolution of area

Let $A(t)$ be the area for the **unnormalized** flow. The rate of change of area is the negative of the total scalar curvature. On a closed surface this integral is constant. Writing $C=\int_\Sigma R(\cdot,0)\,d\mu_{g_0}$, we obtain

$$
A(t)=A(0)-Ct.
$$

For example, when $C=0$ the flow already preserves area. When $C>0$, the formula gives an upper bound $A(0)/C$ for its lifetime, since a smooth metric has positive area.

[Total scalar curvature in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionTwo/EquivariantRoundMetricNormalization.lean#L71-L74) · [Area formula in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionTwo/EquivariantRoundMetricNormalization.lean#L90-L94) · [Proof guide](https://ricciflow.org/sitemap/#flow-surfaces-geometry-area)

## Maximal time for positive initial curvature

For a closed connected surface with $R(\cdot,0)>0$, the maximal unnormalized solution lasts exactly until $T=A(0)/C$. The area calculation alone leaves open the possibility of an earlier singularity. The extension argument rules it out.

[Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Thurston/SurfaceFlowMaximalTime.lean#L47-L51) · [Proof guide](https://ricciflow.org/sitemap/#flow-surfaces-estimates-lifetime)

## Hamilton’s entropy

For a closed connected surface evolving by Ricci flow with positive scalar curvature throughout the regular times, the derivative of the surface entropy is nonpositive. The identity expresses it as the negative of two integrals of squares. One measures the trace-free part of the Hessian of a potential.

[Two squares in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionTwo/SurfaceEntropyFlow.lean#L185-L204) · [Sign of the derivative in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionTwo/SurfaceEntropyFlow.lean#L210-L217) · [Proof guide](https://ricciflow.org/sitemap/#flow-surfaces-sphere-entropy)

## Approach to round curvature

Let $g(t)$ be a maximal unnormalized Ricci flow on a closed connected surface with positive initial scalar curvature and finite maximal time $T$. Rescaling the metric by $1/(2(T-t))$ multiplies its scalar curvature by $2(T-t)$. The estimate gives constants $B,\delta>0$ such that

$$
\left|2(T-t)R(x,t)-2\right|\leq B(T-t)^\delta
\qquad (x\in\Sigma,\ 0\leq t<T).
$$

Thus the rescaled Gaussian curvature tends uniformly to one. Smooth convergence of the metrics in the original coordinates requires control of derivatives as well.

[Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Thurston/SurfaceIsometryInvariantRoundMetric.lean#L92-L105) · [Proof guide](https://ricciflow.org/sitemap/#flow-surfaces-sphere-round-rate) · [Verify locally](../checking.md#surfaces)

## A round metric with the original symmetries

If a closed connected surface carries a metric of strictly positive curvature, it admits a metric of Gaussian curvature one for which every isometry of the original metric is still an isometry.

[Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Thurston/SurfaceIsometryInvariantRoundMetric.lean#L107-L121) · [Isometries along Ricci flow](../README.md#uniqueness-and-splitting)

---

For the results on area, lifetime, entropy and roundness, see [DifferentialGeometry and its contributors](../theorems.md#credits-differentialgeometry). The guides above also draw on [Tau Ceti, PaperLib and RiemannDynamics](../theorems.md#contributors). For the written convergence proof see Bennett Chow and Dan Knopf, *The Ricci Flow: An Introduction*, Chapter 5 (`chapter5.tex`, `MainSurfaceTheorem`, `NegativeEulerTheorem`, `ZeroEulerTheorem`, `ConvergeForr>0` and §`MixedSignSphere`).

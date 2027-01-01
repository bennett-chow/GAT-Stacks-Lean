[GAT Stacks Lean](../README.md) · [Ricci Flow in Stacks](https://ricciflow.org/sitemap/#ricci-flow)

# Ricci Flow

Hamilton’s equation evolves a Riemannian metric $g(t)$ by its Ricci curvature,

$$
\frac{\partial g}{\partial t}=-2\operatorname{Ric}(g(t)), \qquad g(0)=g_0.
$$

On a surface the Ricci tensor is a multiple of the metric, so the flow preserves angles. In three dimensions it can change the shape of a sphere even as the sphere shrinks. These two cases lead to different convergence questions.

## [Basic theory of Ricci flow](https://ricciflow.org/sitemap/#flow-existence)

On a closed manifold of positive dimension, every smooth initial metric gives a smooth solution on some interval $[0,T)$ with $T>0$. The proof first solves a strictly parabolic equation and then pulls the solution back by diffeomorphisms to recover Hamilton’s equation.

[Short-time existence in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/Existence.lean#L22-L41) · [Verify locally](checking.md#differentialgeometry)

## [Surfaces](surfaces/README.md)

The integral of scalar curvature is constant under unnormalized flow. It determines how fast the area changes and supplies the scale for comparing the metrics at different times.

[Area and total curvature](surfaces/README.md#evolution-of-area) · [Positive curvature and roundness](surfaces/README.md#approach-to-round-curvature)

## [Three-manifolds](three-manifolds/README.md)

Hamilton’s theorem takes a closed connected three-manifold admitting a metric of positive Ricci curvature and produces a metric of constant positive sectional curvature. The resulting spherical space form need not be the sphere itself.

[Hamilton’s theorem in Lean](three-manifolds/README.md#hamiltons-three-manifold-theorem)

## [Higher dimensions](https://ricciflow.org/sitemap/#flow-high-dimensional)

A uniform curvature bound on compact time intervals and a uniform positive lower bound for the injectivity radius at the basepoints at time zero give smooth subsequential convergence for complete connected pointed Ricci flows of fixed positive dimension on a common open interval containing zero. For limits that can be singular, see [metric flows](heat-flow-and-monotonicity/README.md).

[Hamilton’s compactness theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/Hamilton.lean#L31-L48) · [Verify locally](checking.md#differentialgeometry)

## [Heat flow and monotonicity](heat-flow-and-monotonicity/README.md)

Heat kernels give probability measures on earlier time slices. Comparing those measures lets us discuss limits of flows even when smooth coordinate charts are unavailable.

[The distance between metric flows](heat-flow-and-monotonicity/README.md#the-distance-between-metric-flows) · [Compactness](heat-flow-and-monotonicity/README.md#compactness) · [Length spaces](heat-flow-and-monotonicity/README.md#length-spaces)

## [Uniqueness and splitting](https://ricciflow.org/sitemap/#flow-uniqueness)

On a closed manifold, pulling a Ricci flow back by an isometry of the initial metric gives a second solution with the same initial data. Forward uniqueness therefore keeps the map an isometry at every later time of the flow.

[Forward uniqueness in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Compact.lean#L59) · [Preservation of isometries in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Isometry.lean#L36-L47) · [Verify locally](checking.md#differentialgeometry)

## [Ricci Flow Research](https://ricciflow.org/sitemap/#ricci-flow-research)

The research readings ask, among other questions, when the geometry at one time determines an entire ancient flow. The directory identifies proposals still under review.

---

The surface, existence, compactness and uniqueness links cite DifferentialGeometry. See the [library’s contributors](checking.md#surfaces) and the individual project pages for credits. The metric flow project has [separate credits and source notices](../projects/BamlerCompactness/README.md#credits).

[Find a declaration by Lean name](../declarations.md) · [Source versions and local checks](checking.md)

For the mathematical background see Bennett Chow and Dan Knopf, *The Ricci Flow: An Introduction*, Chapters 3, 5 and 6. The theorem labels in the authors’ sources are `ShortTimeExistenceTheorem` (`chapter3.tex`), `MainSurfaceTheorem` (`chapter5.tex`) and `Ham3ManTheorem` (`chapter6.tex`).

[GAT Stacks Lean](../README.md) · [Ricci Flow in Stacks](https://ricciflow.org/sitemap/#ricci-flow) · [Acknowledgments](https://ricciflow.org/acknowledgments/#flow)

# Ricci Flow

[Results in Lean](results.md) · Existence, uniqueness and extension, Surfaces, Heat kernels and pointed entropy, Rigidity of hyperbolic pieces.

Hamilton’s equation evolves a Riemannian metric $g(t)$ by its Ricci curvature,

$$
\frac{\partial g}{\partial t}=-2\operatorname{Ric}(g(t)), \qquad g(0)=g_0.
$$

On a surface the Ricci tensor is a multiple of the metric, so the flow preserves angles. In three dimensions it can change the shape of a sphere even as the sphere shrinks. These two cases lead to different convergence questions.

## [Basic theory of Ricci flow](https://ricciflow.org/sitemap/#flow-existence)

On a closed manifold of positive dimension, every smooth initial metric gives a smooth solution on some interval $[0,T)$ with $T>0$. The proof first solves a strictly parabolic equation and then pulls the solution back by diffeomorphisms to recover Hamilton’s equation.

[Short-time existence in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/Existence.lean#L22-L41) · [Verify locally](checking.md#differentialgeometry)

[Hamilton’s extension theorem in every dimension](theorems.md#bounded-curvature) · [Interior estimates](theorems.md#inner-ball) · [Smooth compactness](theorems.md#smooth-compactness) · [More theorems in Lean](theorems.md)

[The DeTurck pullback](theorems.md#deturck-pullback) · [Interior spacetime charts](theorems.md#interior-charts) · [Transport at a fixed point](theorems.md#time-transport)

## [Surfaces](surfaces/README.md)

The integral of scalar curvature is constant under unnormalized flow. It determines how fast the area changes and supplies the scale for comparing the metrics at different times.

[Area and total curvature](surfaces/README.md#evolution-of-area) · [Positive curvature and roundness](surfaces/README.md#approach-to-round-curvature)

## [Three-manifolds](three-manifolds/README.md)

Hamilton’s theorem takes a closed connected three-manifold admitting a metric of positive Ricci curvature and produces a metric of constant positive sectional curvature. The resulting spherical space form need not be the sphere itself.

[Hamilton’s theorem in Lean](three-manifolds/README.md#hamiltons-three-manifold-theorem)

## [Higher dimensions](https://ricciflow.org/sitemap/#flow-high-dimensional)

A uniform curvature bound on compact time intervals and a uniform positive lower bound for the injectivity radius at the basepoints at time zero give smooth subsequential convergence for complete connected pointed Ricci flows of fixed positive dimension on a common open interval containing zero. For limits that can be singular, see [metric flows](heat-flow-and-monotonicity/README.md).

When all sectional curvatures lie in the same interval $(1,4]$, the [differentiable sphere theorem](theorems.md#sphere-pinching) identifies a closed simply connected manifold of dimension at least two up to diffeomorphism.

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

DifferentialGeometry supplies the results on short-time existence, smooth compactness, uniqueness and the approach to round curvature. The [theorem guides](theorems.md#contributors) also credit the authors of other formalizations, including those in PoincareLib, PaperLib and Tau Ceti. See the [library’s contributors](checking.md#surfaces) and the individual project pages for credits. The metric flow project has [separate credits and source notices](../projects/BamlerCompactness/README.md#credits).

[Find a declaration by Lean name](../declarations.md) · [Source versions and local checks](checking.md)

For the mathematical background see Bennett Chow and Dan Knopf, *The Ricci Flow: An Introduction*, Chapters 3, 5 and 6. The theorem labels in the authors’ sources are `ShortTimeExistenceTheorem` (`chapter3.tex`), `MainSurfaceTheorem` (`chapter5.tex`) and `Ham3ManTheorem` (`chapter6.tex`).

## Lean sources

Bounds for heat kernels help compare different times along a flow. Compactness then allows a sequence of flows to approach a singular limit.

### An early metric project

**Historical source**  
Bennett Chow, with Riemannian metric code by Sébastien Gouëzel

The historical project explores the definitions needed for Riemannian metrics. It contains placeholders for the intended flow theory.

[GitHub repository](../projects/EarlyFlow/README.md) · [Source in Lean](../projects/EarlyFlow/RiemannianGeometry/Geometry_Manifold_Riemannian_Basic.lean) · [Earlier work](../projects/EarlyFlow/README.md#earlier-work)

### Perelman pseudolocality

**Complete Lean formalization**

Peng Lu formalized the theorem with assistance from Codex. Bennett Chow contributed supporting code for distance cutoffs and their initial gradient estimates.

A ball with an initial lower bound on scalar curvature and an almost Euclidean isoperimetric inequality has short-time curvature control on a smaller moving ball. The complete case assumes a uniform curvature bound on the time interval. On a closed manifold, compactness supplies this bound.

[GitHub repository](../projects/Pseudolocality/) · [Paper](https://arxiv.org/abs/math/0211159) · [Theorem in Lean](../projects/Pseudolocality/RicciFlow/Pseudolocality/Theorems/Complete.lean#L34) · [Proof guide](../projects/Pseudolocality/README.md#proof-guide) · [Verify locally](../projects/Pseudolocality/README.md#verify-locally)

[Closed and complete flows, both estimates](../projects/Pseudolocality/README.md#four-forms-of-the-estimate)

### Coefficients of an evolving heat operator

**Selected results formalized in Lean**  
Bennett Chow and the RicciFlow contributors

This early project studies regularity of the coefficients in the heat equation for a changing metric.

[GitHub repository](../projects/Kernel/README.md) · [Source in Lean](../projects/Kernel/RicciFlow/Analysis/Heat/Evolving/CoefficientRegularity.lean) · [Earlier work](../projects/Kernel/README.md#earlier-work)

### Time-dependent heat kernels

**Selected results formalized in Lean**  
Peng Lu, with supporting code by Bennett Chow and the RicciFlow contributors

A parametrix gives a first approximation to a fundamental solution. The correction estimates must control its error in time.

[GitHub repository](../projects/Parametrix/README.md) · [Source in Lean](../projects/Parametrix/RicciFlow/Analysis/Heat/Evolving/Kernel.lean) · [Earlier work](../projects/Parametrix/README.md#earlier-work)

### Conjugate heat kernels under smooth convergence

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu

Peng Lu’s compactness argument applies to conjugate heat kernels along smoothly converging pointed closed Ricci flows. The application must establish that convergence.

[GitHub repository](../projects/HeatLimits/README.md) · [Source in Lean](../projects/HeatLimits/RicciFlow/VolumeDichotomy/PengLuCompactnessTheorem.lean#L36) · [Earlier work](../projects/HeatLimits/README.md#earlier-work)

### Pointed entropy and the heat kernel

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu

In Bamler’s entropy estimates, averaging the pointed W entropy over scales relates it to Nash entropy. The source derives a bound from a lower bound on Nash entropy at a given scale.

[GitHub repository](../projects/BamlerI/README.md) · [Source in Lean](../projects/BamlerI/RicciFlow/Bamler/Entropy/PointedPerelmanAverage.lean#L127) · [Earlier work](../projects/BamlerI/README.md#earlier-work)

### Distances between probability measures

**Selected results formalized in Lean**  
Ayush Khaitan, Bennett Chow and Peng Lu

Measures on two time slices are compared through a common metric space. This supporting library develops estimates for mean distance and variance.

[GitHub repository](../projects/Ayush/README.md) · [Source in Lean](../projects/Ayush/RicciFlow/MeasureTheory/MetricMeanDistance/Kernel.lean) · [Earlier work](../projects/Ayush/README.md#earlier-work)

### Compactness of metric flows

**Selected results formalized in Lean**  
Bennett Chow, Peng Lu and Ayush Khaitan

The library develops Bamler’s compactness argument for super Ricci flows. The Stacks edition gives a guided selection with the assumptions and checks for individual results.

[GitHub repository](../projects/Compactness/README.md) · [Source in Lean](../projects/Compactness/RicciFlow/Bamler/MetricFlow/PairFutureContinuousVaryingFull.lean) · [Earlier work](../projects/Compactness/README.md#earlier-work)

### Regular points in limits of Ricci flows

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu, with supporting code by Ayush Khaitan

Bamler’s structure theory asks where a limiting metric flow admits smooth space-time charts. This development treats parts of that problem.

[GitHub repository](../projects/Bamler/README.md) · [Source in Lean](../projects/Bamler/RicciFlow/Bamler/Spacetime/InteriorManifold.lean) · [Earlier work](../projects/Bamler/README.md#earlier-work)

### Noncollapsed limits of closed flows

**Selected results formalized in Lean**  
Bennett Chow, Peng Lu and Ayush Khaitan

The source organizes estimates on closed flows used in Bamler’s structure theory. The full structure theorem remains a separate goal.

[GitHub repository](../projects/ClosedFlow/README.md) · [Source in Lean](../projects/ClosedFlow/RicciFlow/Bamler/Skeleton.lean) · [Earlier work](../projects/ClosedFlow/README.md#earlier-work)

### Cylindrical flows

**Definitions and statements**  
Bennett Chow and the RicciFlow contributors

The file states conditions on the data for the cylindrical-flow argument of Bamler and Lai. Existence and geometric identification of the data are separate questions.

[GitHub repository](../projects/BamlerLai/README.md) · [Source in Lean](../projects/BamlerLai/Skeleton.lean) · [Earlier work](../projects/BamlerLai/README.md#earlier-work)

### Bryant blow-ups at a first singular time

**Conditional Lean result**  
GenericTypeI contributors

The proposed conclusion concerns three-dimensional Ricci flow. The implication in this edition assumes eight manuscript results and three further hypotheses. It requires a separate development version of the geometry library.

[GitHub repository](../projects/TypeI/README.md) · [Source in Lean](../projects/TypeI/GenericTypeI/Main.lean#L5827) · [Earlier work](../projects/TypeI/README.md#earlier-work)

[Source credits and versions](../projects/CREDITS.md)

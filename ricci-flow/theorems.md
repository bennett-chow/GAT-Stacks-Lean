[Ricci Flow](README.md) · [Proofs by subject](https://ricciflow.org/threetheorems/lean-proofs/#lean-ricci-flow) · [Acknowledgments](https://ricciflow.org/acknowledgments/#flow)

# Ricci flow theorems and their proofs in Lean

Where does a curvature bound enter the proof? It can control derivatives, prevent a singularity or give smooth convergence after passage to a subsequence. Each link below opens the corresponding declaration in the authors’ source at a fixed revision. The scope described here comes from the statements and project records.

[Local theory](#local-theory) · [Surfaces](#surfaces) · [Limits and three-manifolds](#limits-and-three-manifolds) · [Sphere theorem](#sphere-pinching) · [Harnack and monotonicity](#harnack-and-monotonicity) · [Verify locally](#verify-locally) · [Contributors](#contributors)

## Local theory

<a name="deturck-pullback"></a>

### Recovering Ricci flow from the DeTurck equation

**Theorem in Lean** · The Formal Papers Authors · PaperLib

On a closed manifold, pulling a smooth Ricci–DeTurck solution back along the flow of the negative DeTurck field cancels the Lie derivative. The initial metric stays fixed under the pullback at time zero.

The pullback theorem takes the parabolic solution as input. The short-time existence proof combines it with a construction of that solution. The uniqueness argument in the reading is separate. The module uses the TauCeti namespace in PaperLib.

[GitHub repository](https://github.com/google-deepmind/formal-papers/tree/8391c739c56881e15eedc60678b787bd7d558f9f) · [Theorem in Lean](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Geometry/GeometricFlowsMinMax/DeTurckPullback.lean#L965) · [Verify locally](#check-paperlib) · [Code credits](#credits-paperlib) · [Reading](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/basic/short-time-existence-and-uniqueness.html#lean-deturck-pullback) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-deturck-pullback)

- Pullback · [`TauCeti.Manifold.isSmoothRicciFlowOn_pullback_of_ricciDeTurck`](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Geometry/GeometricFlowsMinMax/DeTurckPullback.lean#L965)
- DeTurck existence · [`TauCeti.Manifold.exists_short_time_smooth_ricciDeTurck`](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Geometry/GeometricFlowsMinMax/DeTurckExistence.lean#L592)
- Short-time solution · [`TauCeti.Manifold.exists_short_time_smooth_ricci_flow`](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Geometry/GeometricFlowsMinMax/RicciDeTurck.lean#L26)

```sh
lake build PaperLib.Geometry.GeometricFlowsMinMax.DeTurckPullback
```

<a name="tensor-preservation"></a>

### Hamilton’s weak tensor maximum principle

**Theorem in Lean** · The DifferentialGeometry contributors

For a symmetric tensor on the tangent bundle, a parabolic inequality with drift and a reaction that is nonnegative on null vectors preserve nonnegativity.

Test the reaction on a vector where the form first vanishes. The Lean statement includes regularity and initial nonnegativity. The reading treats a general vector bundle. Constancy of rank and parallel transport of the kernel require further arguments.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Tensor/Weak.lean#L479) · [Verify locally](#check-differentialgeometry) · [Code credits](#credits-differentialgeometry) · [Reading](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/basic/tensor-maximum-principle.html#lean-tensor-preservation) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-tensor-preservation)

- Weak principle · [`DifferentialGeometry.Analysis.Parabolic.hamilton_tensor_weak_maximum_principle`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Tensor/Weak.lean#L479)

```sh
lake build DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
```

<a name="weighted-estimates"></a>

### Curvature derivatives at positive time

**Theorem in Lean** · The DifferentialGeometry contributors

With a complete initial metric and a uniform curvature bound, the estimate controls every spatial derivative of curvature. For each derivative, one power of elapsed time compensates for the growth of the squared norm.

The time factor compensates for the possible growth of the derivative near the initial time. Dividing by it and taking a square root gives the inverse half power of elapsed time for each derivative. The other link on the page gives the estimate away from the initial time.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/TimeWeighted.lean#L27) · [Verify locally](#check-differentialgeometry) · [Code credits](#credits-differentialgeometry) · [Reading](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/basic/derivative-estimates.html#lean-weighted-estimates) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-weighted-estimates)

- Weighted estimate · [`DifferentialGeometry.RicciFlow.time_weighted_curvature_derivative_bound_of_complete`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/TimeWeighted.lean#L27)
- Existence of a bound · [`DifferentialGeometry.RicciFlow.exists_time_weighted_curvature_derivative_bound`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/TimeWeighted.lean#L85)

```sh
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.TimeWeighted
```

<a name="inner-ball"></a>

### Shi’s interior estimate on a fixed ball

**Special case in Lean** · The DifferentialGeometry contributors

On a compact ball for a reference metric, assume curvature control and uniform comparison with the evolving metrics. After a positive wait, all curvature derivatives are bounded on a smaller ball.

The comparison constant determines how far the ball must shrink. To use this form with an initial ball, first obtain the comparison from the metric evolution. The radii in the two formulations may differ.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/TerminalLocalBounds.lean#L29) · [Verify locally](#check-differentialgeometry) · [Code credits](#credits-differentialgeometry) · [Reading](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/basic/local-derivative-estimates.html#lean-inner-ball) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-inner-ball)

- Interior estimate · [`DifferentialGeometry.RicciFlow.Estimates.Shi.curvature_derivative_bound_on_fixed_inner_ball`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/TerminalLocalBounds.lean#L29)

```sh
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.TerminalLocalBounds
```

<a name="bounded-curvature"></a>

### Hamilton’s extension theorem in every dimension

**Theorem in Lean** · FrenzyMath and PKU@AI4Math

On a closed manifold, a uniform curvature bound up to a finite endpoint gives a longer Ricci flow agreeing with the original metric at every earlier time.

The curvature bound gives a smooth metric at the endpoint. Start a new solution there and match its derivatives to those of the original solution. See Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Theorem 3.11 and Proposition 4.12. The dimension is a parameter throughout the Lean statements.

[GitHub repository](https://github.com/frenzymath/PoincareConjecture/tree/62db01af9388dc1d9b56b66d6674f4c09b2318a2) · [Book](https://arxiv.org/abs/math/0607607) · [Theorem in Lean](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib/Geometry/RicciFlow/Local/ExistenceUniquenessContinuation.lean#L40) · [Verify locally](#check-poincarelib) · [Code credits](#credits-poincarelib) · [Reading](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/basic/long-time-existence-and-finite-time-singularities.html#lean-bounded-curvature) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-bounded-curvature)

- Continuation · [`PoincareMT.ricciFlowContinuation`](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib/Geometry/RicciFlow/Local/ExistenceUniquenessContinuation.lean#L40)
- Exact statement · [`PoincareMT.RicciFlowContinuation`](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib/Geometry/RicciFlow/Local/Theory.lean#L32)
- Short-time existence · [`PoincareMT.shortTimeRicciFlowExistence`](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib/Geometry/RicciFlow/Local/ShortTime.lean#L48)
- Uniqueness · [`PoincareMT.ricciFlowUniqueness`](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib/Geometry/RicciFlow/Local/ShortTime.lean#L64)

<a name="energy-criterion"></a>

### An energy criterion for forward uniqueness

**Conditional result in Lean** · The DifferentialGeometry contributors

Lean deduces equality of the metrics from equality initially and the stated bounds, integrability and regularity of the difference energy. The estimates on a complete manifold are a separate part of the argument.

An upper bound for the derivative by a constant times the energy forces an initially zero energy to remain zero. The criterion assumes this inequality for the global energy. The cutoff argument in the reading addresses the difficulty of working on an infinite manifold. The criterion alone does not establish the Chen–Zhu theorem.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Noncompact.lean#L119) · [Verify locally](#check-differentialgeometry) · [Code credits](#credits-differentialgeometry) · [Reading](https://ricciflow.org/threetheorems/foundations/ricci-flow-uniqueness/complete.html#lean-energy-criterion) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-energy-criterion)

- Uniqueness criterion · [`DifferentialGeometry.RicciFlow.forward_unique_of_noncompact_criterion`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Noncompact.lean#L119)
- Energy hypotheses · [`DifferentialGeometry.RicciFlow.NoncompactForwardUniquenessCriterion`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Noncompact.lean#L103)

```sh
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Noncompact
```

## Surfaces

<a name="normalized-clock"></a>

### Changing the clock to normalize volume

**Theorem in Lean** · Tau Ceti · Axel Delaval, Zhiyuan Zhang and Leheng Chen

On a nonempty closed manifold, rescale a smooth flow on an open time interval and use the new time variable. The rescaled family satisfies the volume-normalized Ricci flow equation.

The positive scale factor determines a strictly increasing clock. Compose the rescaled metric with the inverse clock on its image. On a surface, preservation of area and Gauss–Bonnet identify the mean scalar curvature with the constant in the reading. The change of time alone gives no convergence.

[GitHub repository](https://github.com/TauCetiProject/TauCeti/tree/234714a1a489a8e5fb9e014c0882eb7973da31ee) · [Theorem in Lean](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/Geometry/RicciFlow/Volume/Normalization.lean#L134) · [Verify locally](#check-tau-ceti) · [Code credits](#credits-tau-ceti) · [Reading](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/surfaces/topics/equivalence.html#lean-normalized-clock) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-normalized-clock)

- Change of time · [`TauCeti.IsRicciFlowOn.isVolumeNormalizedRicciFlowOn_volumeNormalizedFamily`](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/Geometry/RicciFlow/Volume/Normalization.lean#L134)

```sh
lake build TauCeti.Geometry.RicciFlow.Volume.Normalization
```

<a name="surface-bounds"></a>

### Scalar curvature under normalized surface flow

**Selected results formalized in Lean** · The Formal Papers Authors · PaperLib

On a closed connected surface, assume a smooth normalized flow. For negative average curvature the scalar curvature approaches its average exponentially if the flow continues for all time. At zero average the estimate gives a uniform bound. For positive average it gives control on each finite interval.

The constants depend only on the initial metric. For positive average the lower bound in the Lean statement can become more negative as time increases. It is weaker than the decaying lower bound in Chow and Knopf, The Ricci Flow: An Introduction, Chapter 5, Proposition 5.18. The proof uses the curvature potential and the Bochner formula. PaperLib separately assumes a form of the Hamilton–Chow convergence theorem. The estimates here do not give smooth convergence of the metrics.

[GitHub repository](https://github.com/google-deepmind/formal-papers/tree/8391c739c56881e15eedc60678b787bd7d558f9f) · [Theorem in Lean](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Geometry/GeometricFlow/SurfaceRicciFlow.lean#L717) · [Verify locally](#check-paperlib) · [Code credits](#credits-paperlib) · [Reading](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/surfaces/topics/upper-bound.html#lean-surface-bounds) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-surface-bounds)

- Curvature bounds · [`PaperLib.Manifold.chowKnopf_surface_normalizedRicciFlow_scalarCurvature_bounds`](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Geometry/GeometricFlow/SurfaceRicciFlow.lean#L717)
- All positive times · [`PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.exists_surface_scalarCurvature_bounds_Ici`](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Geometry/GeometricFlow/SurfaceRicciFlow.lean#L801)
- Finite interval · [`PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.exists_surface_scalarCurvature_bounds_Ico`](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Geometry/GeometricFlow/SurfaceRicciFlow.lean#L825)

```sh
lake build PaperLib.Geometry.GeometricFlow.SurfaceRicciFlow
```

<a name="three-models"></a>

### Uniformization of the simply connected cover

**Alternative proof in Lean** · Will (Ziang) Li, with assistance from Claude

Apply the trichotomy to the universal cover. It is biholomorphic to the disk, the plane or the Riemann sphere. The analytic proof uses Green functions. The reading uses convergence of Ricci flow and identifies the model by genus.

A simply connected Riemann surface embeds holomorphically as a domain in the sphere. The domain theorem gives the three possibilities. For a closed surface the existence of a holomorphic universal cover and the choice of model by genus are additional steps. This proof makes no Ricci flow convergence assertion.

[GitHub repository](https://github.com/will1491/RiemannDynamics/tree/b3fa37cc0f18a23ea66b654ea3f73eb472129010) · [Theorem in Lean](https://github.com/will1491/RiemannDynamics/blob/b3fa37cc0f18a23ea66b654ea3f73eb472129010/RiemannDynamics/Uniformization/Trichotomy.lean#L180) · [Verify locally](#check-riemanndynamics) · [Code credits](#credits-riemanndynamics) · [Reading](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/surfaces/uniformization.html#lean-three-models) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-three-models)

- Trichotomy · [`RiemannDynamics.uniformization_trichotomy`](https://github.com/will1491/RiemannDynamics/blob/b3fa37cc0f18a23ea66b654ea3f73eb472129010/RiemannDynamics/Uniformization/Trichotomy.lean#L180)

## Limits and three-manifolds

<a name="smooth-compactness"></a>

### Hamilton’s smooth compactness theorem

**Theorem in Lean** · The DifferentialGeometry contributors

Take complete connected pointed flows on a common open interval containing time zero. Uniform curvature bounds on compact time intervals and an injectivity radius bound from below at the marks at time zero give a smoothly convergent subsequence with complete limit slices.

The injectivity radius bound prevents collapse at the mark. Curvature derivative bounds allow one to pass to a smooth limit. Here zero lies inside the time interval. An argument that needs convergence at a terminal time must also control the endpoint.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/Hamilton.lean#L31) · [Verify locally](#check-differentialgeometry) · [Code credits](#credits-differentialgeometry) · [Reading](https://ricciflow.org/threetheorems/pointed-flows/#lean-smooth-compactness) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-smooth-compactness)

- Compactness · [`DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.compactnessSolution`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/Hamilton.lean#L31)

```sh
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.Hamilton
```

<a name="ivey-bound"></a>

### Hamilton–Ivey pinching

**Theorem in Lean** · The DifferentialGeometry contributors

On a closed three-manifold an initial lower bound for the curvature operator gives a time-dependent logarithmic estimate wherever the least eigenvalue is negative.

The Lean formula uses the curvature operator whose trace is half the scalar curvature. Double its eigenvalues to compare with the trace convention in the reading, and double the initial lower-bound constant as well. The second theorem gives the estimate at large curvature.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/MaximumPrinciple.lean#L4156) · [Verify locally](#check-differentialgeometry) · [Code credits](#credits-differentialgeometry) · [Reading](https://ricciflow.org/threetheorems/foundations/hamilton-ivey/#lean-ivey-bound) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-ivey-bound)

- Pinching · [`DifferentialGeometry.RicciFlow.hamilton_ivey_pinching`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/MaximumPrinciple.lean#L4156)
- Asymptotic pinching · [`DifferentialGeometry.RicciFlow.hamilton_ivey_asymptotic_pinching`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/MaximumPrinciple.lean#L4227)

```sh
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.MaximumPrinciple
```

<a name="steady-bryant"></a>

### Brendle’s uniqueness theorem in dimension three

**Theorem in Lean** · Pavel Deecalov

A complete connected nonflat steady gradient soliton with spatial noncollapsing at all scales agrees with the Bryant model up to scale and diffeomorphism. The potential can also change by a constant.

The statement constructs a model in the specified class and compares any other member with it. The Lean condition tests balls in a fixed metric. The reading states a parabolic noncollapsing condition. Distinguish these hypotheses when applying the result. Classification of arbitrary ancient solutions requires more than the steady case.

[GitHub repository](https://github.com/deecalov/bryant-soliton-lean/tree/ad79f5384ec03252132e5002d2eac556f2a3932b) · [Paper](https://arxiv.org/abs/1202.1264) · [Theorem in Lean](https://github.com/deecalov/bryant-soliton-lean/blob/ad79f5384ec03252132e5002d2eac556f2a3932b/geometry/model/BryantModelClassification.lean#L25) · [Verify locally](#check-bryant-soliton) · [Code credits](#credits-bryant-soliton) · [Reading](https://ricciflow.org/threetheorems/ricci-solitons/steady-solitons/bryant-rigidity.html#lean-steady-bryant) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-steady-bryant)

- Existence and uniqueness · [`BryantVerification.Symmetry.certifiedBryantModel3_existence_and_uniqueness`](https://github.com/deecalov/bryant-soliton-lean/blob/ad79f5384ec03252132e5002d2eac556f2a3932b/geometry/model/BryantModelClassification.lean#L25)
- Spatial hypotheses · [`BryantVerification.Symmetry.SteadyNoncollapsed3`](https://github.com/deecalov/bryant-soliton-lean/blob/ad79f5384ec03252132e5002d2eac556f2a3932b/geometry/src/BryantSymmetry/Defs.lean#L21)

<a name="smooth-neighborhoods"></a>

### Canonical neighborhoods on a smooth closed flow

**Related theorem in Lean** · The DifferentialGeometry contributors

For a fixed smooth flow on a closed connected oriented three-manifold, the Lean theorem supplies canonical neighborhoods above a scalar curvature threshold that can depend on the flow.

Fix the accuracy first. The proof supplies constants, then a threshold for each flow. The statement in the reading asks for uniform control in terms of the specified geometric data. Passing through a surgery requires another argument.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Paper](https://arxiv.org/abs/math/0303109) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/AncientExtension.lean#L693) · [Verify locally](#check-differentialgeometry) · [Code credits](#credits-differentialgeometry) · [Reading](https://ricciflow.org/threetheorems/canonical-neighborhoods/#lean-smooth-neighborhoods) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-smooth-neighborhoods)

- Smooth flow · [`DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.smooth_canonical_neighborhood`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/AncientExtension.lean#L693)

```sh
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientExtension
```

<a name="long-surgery"></a>

### Existence of a flow with surgery for the long-time argument

**Theorem in Lean** · The DifferentialGeometry contributors

From a closed oriented three-dimensional stage and its metric, the Lean proof constructs a surgery history and a nonincreasing surgery parameter tending to zero, with the admissibility conditions used for long-time analysis.

Open the statement to see which conditions the construction supplies. In particular, distinguish this history from the one used for the disk argument in finite extinction. The two constructions in the reading have different purposes.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Paper](https://arxiv.org/abs/math/0303109) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/LongTime/RouteWLateSequence.lean#L32) · [Verify locally](#check-differentialgeometry) · [Code credits](#credits-differentialgeometry) · [Reading](https://ricciflow.org/threetheorems/surgery/#lean-long-surgery) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-long-surgery)

- Existence · [`DifferentialGeometry.RicciFlow.EventData.ObservedHistory.a12EnhancedFull_v11fin0`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/LongTime/RouteWLateSequence.lean#L32)
- Admissibility statement · [`DifferentialGeometry.RicciFlow.LongTime.enhancedSurgeryFullExistence`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/LongTime/EnhancedProfileFull.lean#L177)

```sh
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RouteWLateSequence
```

<a name="simply-connected-extinction"></a>

### Finite extinction in the simply connected case

**Special case in Lean** · The DifferentialGeometry contributors

The formalization constructs a controlled extinction history starting from a metric on a closed simply connected oriented three-manifold.

The formal statement includes the history needed to reconstruct the initial manifold in the Poincaré argument. Perelman’s Theorem 1.1 applies more generally when the prime decomposition has no aspherical factors.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Paper](https://arxiv.org/abs/math/0307245) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Extinction/Existence.lean#L19) · [Verify locally](#check-differentialgeometry) · [Code credits](#credits-differentialgeometry) · [Reading](https://ricciflow.org/threetheorems/finite-extinction/#lean-simply-connected-extinction) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-simply-connected-extinction)

- Controlled extinction · [`DifferentialGeometry.RicciFlow.Surgery.exists_poincare_controlled_extinction`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Extinction/Existence.lean#L19)

```sh
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Existence
```

<a name="poincare-morgan-tian"></a>

### Poincaré by the Morgan–Tian route

**Alternative formalization in Lean** · FrenzyMath and PKU@AI4Math

For a closed simply connected topological three-manifold the conclusion is a homeomorphism to the three-sphere. The smooth version gives a diffeomorphism.

The proof assembles the Hamilton–Perelman argument following Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Corollary 0.2(a). The links go to the final proof terms and the definition of the topological statement. The comparator challenge file specifies the targets separately. The earlier DifferentialGeometry edition has its own proof guide and evidence.

[GitHub repository](https://github.com/frenzymath/PoincareConjecture/tree/62db01af9388dc1d9b56b66d6674f4c09b2318a2) · [Paper](https://arxiv.org/abs/2610.08329) · [Theorem in Lean](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib/Topology/Manifold/Poincare.lean#L30) · [Verify locally](#check-poincarelib) · [Code credits](#credits-poincarelib) · [Reading](https://ricciflow.org/threetheorems/reconstruction/#lean-poincare-morgan-tian) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-poincare-morgan-tian)

- Topological theorem · [`PoincareMT.topologicalPoincareSkeleton`](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib/Topology/Manifold/Poincare.lean#L30)
- Smooth theorem · [`PoincareMT.smoothPoincareSkeleton`](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib/Topology/Manifold/Poincare.lean#L23)
- Topological statement · [`PoincareMT.TopologicalPoincare`](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/PoincareLib/Topology/Manifold/Poincare/Statement.lean#L31)

<a name="interior-charts"></a>

### Interior charts for a Ricci flow spacetime

**Selected results formalized in Lean** · Bennett Chow and Peng Lu, with supporting code by Ayush Khaitan

Given a spacetime atlas, restrict to interior times and a fixed spatial dimension. The restricted charts are open embeddings and cover that part of the spacetime. This construction assumes an atlas and gives no dimension bound for the singular set.

Start with a chart at an interior time. Restrict its time interval to its interior and take the image in the fixed-dimensional part. These maps give the charts in the Lean construction. The existence of the regular part in a limit and its smooth structure are separate issues.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/0419fbbb8445c8fea0a2ad78d80f56e381193842/projects/Bamler) · [Paper](https://arxiv.org/abs/2009.03243) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/0419fbbb8445c8fea0a2ad78d80f56e381193842/projects/Bamler/RicciFlow/Bamler/Spacetime/InteriorManifold.lean#L72) · [Verify locally](#check-gat-stacks-lean) · [Code credits](#credits-gat-stacks-lean) · [Reading](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/high-dimensional/singular-limits.html#lean-interior-charts) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-interior-charts)

- Open embeddings · [`RicciFlow.Geometry.RicciFlowSpacetime.InteriorManifold.isOpenEmbedding_ofChart`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/0419fbbb8445c8fea0a2ad78d80f56e381193842/projects/Bamler/RicciFlow/Bamler/Spacetime/InteriorManifold.lean#L72)
- Covering by charts · [`RicciFlow.Geometry.RicciFlowSpacetime.InteriorManifold.exists_eq_ofChart`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/0419fbbb8445c8fea0a2ad78d80f56e381193842/projects/Bamler/RicciFlow/Bamler/Spacetime/InteriorManifold.lean#L91)

<a name="time-transport"></a>

### Transport in time at a fixed point

**Theorem in Lean** · Tau Ceti · Axel Delaval, Zhiyuan Zhang and Leheng Chen

The Ricci evolution of the inner product gives a family of linear isometries starting at the identity. The proof constructs the maps at one spatial point at a time.

The time derivative of each transported vector cancels one of the two Ricci terms from the changing metric. This construction assumes continuously differentiable inner products in time at the chosen point. It makes no claim of smooth dependence on the point. Preserving the holonomy group requires the curvature argument that follows.

[GitHub repository](https://github.com/TauCetiProject/TauCeti/tree/234714a1a489a8e5fb9e014c0882eb7973da31ee) · [Theorem in Lean](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/Geometry/RicciFlow/Transport.lean#L110) · [Verify locally](#check-tau-ceti) · [Code credits](#credits-tau-ceti) · [Reading](https://ricciflow.org/threetheorems/foundations/ricci-flow-uniqueness/holonomy.html#lean-time-transport) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-time-transport)

- Transport in time · [`TauCeti.exists_ricciTransport_Icc`](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/TauCeti/Geometry/RicciFlow/Transport.lean#L110)

```sh
lake build TauCeti.Geometry.RicciFlow.Transport
```

<a name="sphere-pinching"></a>

## The differentiable sphere theorem

**Complete Lean formalization of the globally pinched case**

NEAR AI with DeepSeek V4 · Submitted by Alexander Skidanov

Suppose a closed simply connected Riemannian manifold has dimension at least two. If the sectional curvature of every plane satisfies $1<K\leq 4$, the manifold is diffeomorphic to the standard sphere. The Lean statement takes a smooth torsion-free metric connection as input.

The constants 1 and 4 work simultaneously over the entire manifold. Simon Brendle and Richard Schoen’s [Theorem 1](https://arxiv.org/abs/0705.0766) allows the scale to vary from point to point in dimensions at least four. At each point the largest sectional curvature must be less than four times the smallest and the latter must be positive. Their conclusion also covers manifolds with nontrivial fundamental group.

The first curvature calculation only compares planes in a single tangent space. After choosing a scale there, strict quarter pinching puts the curvature tensor in the interior of the cone of nonnegative complex sectional curvature. See [the algebraic statements](https://github.com/SkidanovAlex/leaneval-deepseek/blob/896822d055dbaee35de1ca04cf46c2bf203000c9/sphere_theorem_differentiable/Submission/Diff/Alg.lean#L79-L95) and Brendle and Schoen, Corollary 22.

For any compact set in the interior of this cone, [Christoph Böhm and Burkhard Wilking’s construction](https://arxiv.org/abs/math/0606187) gives a closed convex set containing it and preserved by the curvature ordinary differential equation. Within this set, as the curvature norm grows, the sectional curvatures become arbitrarily close in ratio. See Brendle and Schoen, Proposition 17. The separate convergence theorem for two-positive curvature operators asks for a different initial condition.

In dimension two the formal proof uses Reeb’s theorem. In dimension at least three, the classical sphere argument supplies a threshold for how close the curvatures must be to one another. Ricci flow produces a metric satisfying that stronger pinching condition. The last step applies the classical result to this metric.

[GitHub repository](https://github.com/SkidanovAlex/leaneval-deepseek/tree/896822d055dbaee35de1ca04cf46c2bf203000c9/sphere_theorem_differentiable) · [Paper](https://arxiv.org/abs/0705.0766) · [Theorem in Lean](https://github.com/SkidanovAlex/leaneval-deepseek/blob/896822d055dbaee35de1ca04cf46c2bf203000c9/sphere_theorem_differentiable/Submission.lean#L47) · [Verify locally](#check-sphere) · [Code credits](#credits-sphere) · [Reading](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/high-dimensional/#lean-sphere-pinching) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-sphere-pinching)

- Theorem in Lean · [`Submission.differentiable_sphere_theorem`](https://github.com/SkidanovAlex/leaneval-deepseek/blob/896822d055dbaee35de1ca04cf46c2bf203000c9/sphere_theorem_differentiable/Submission.lean#L47)
- Curvature hypothesis · [`LeanEval.Geometry.SphereTheorem.QuarterPinched`](https://github.com/leanprover/lean-eval/blob/0e093293afbe96be91504ae6e44947876d3fc84e/generated/sphere_theorem_differentiable/ChallengeDeps.lean#L57-L65)
- Quarter pinching at one point · [`Work.Diff.Alg.quarter_to_pic2`](https://github.com/SkidanovAlex/leaneval-deepseek/blob/896822d055dbaee35de1ca04cf46c2bf203000c9/sphere_theorem_differentiable/Submission/Work/Diff/Alg/quarter_to_pic2.lean#L235)
- Böhm–Wilking pinching set · [`Work.Diff.Alg.pinching_set_exists`](https://github.com/SkidanovAlex/leaneval-deepseek/blob/896822d055dbaee35de1ca04cf46c2bf203000c9/sphere_theorem_differentiable/Submission/Work/Diff/Alg/pinching_set_exists.lean#L84)
- Flow argument · [`Work.Diff.L.flow_end_conn`](https://github.com/SkidanovAlex/leaneval-deepseek/blob/896822d055dbaee35de1ca04cf46c2bf203000c9/sphere_theorem_differentiable/Submission/Work/Diff/L/flow_end_conn.lean#L259)
- Final step · [`Work.Diff.Glue.main_of_contracts`](https://github.com/SkidanovAlex/leaneval-deepseek/blob/896822d055dbaee35de1ca04cf46c2bf203000c9/sphere_theorem_differentiable/Submission/Work/Diff/Glue/main_of_contracts.lean#L37)

## Harnack and monotonicity

<a name="matrix-estimate"></a>

### Hamilton’s matrix Harnack inequality

**Theorem in Lean** · The DifferentialGeometry contributors

On a complete flow with nonnegative curvature operator and curvature bounded on compact time intervals, Hamilton’s quadratic form is nonnegative for every choice of the two test tensors.

For a starting time in the regular interval use the interior theorem. The positive-time version allows the initial endpoint to lie outside the regular interval. The trace estimate follows by choosing test tensors and adding the resulting inequalities.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/MatrixHarnackMaximumPrinciple.lean#L4765) · [Verify locally](#check-differentialgeometry) · [Code credits](#credits-differentialgeometry) · [Reading](https://ricciflow.org/threetheorems/foundations/hamilton-harnack/matrix-proof.html#lean-matrix-estimate) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-matrix-estimate)

- Positive times · [`DifferentialGeometry.RicciFlow.hamilton_matrix_harnack_finite_origin`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/MatrixHarnackMaximumPrinciple.lean#L4765)
- Interior origin · [`DifferentialGeometry.RicciFlow.hamilton_matrix_harnack`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/MatrixHarnackMaximumPrinciple.lean#L4679)
- Closed case · [`DifferentialGeometry.RicciFlow.hamilton_matrix_harnack_of_compact`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/MatrixHarnackMaximumPrinciple.lean#L4802)
- Trace inequality · [`DifferentialGeometry.RicciFlow.hamilton_trace_harnack`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/HamiltonHarnack/TraceHarnack.lean#L29)

```sh
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.MatrixHarnackMaximumPrinciple
```

<a name="entropy-equality"></a>

### Equality in Perelman’s entropy formula

**Theorem in Lean** · The DifferentialGeometry contributors

For a positive solution of the reversed conjugate heat equation on a closed flow, constancy of the entropy on a closed interval of positive backward times characterizes the shrinking soliton equation between them.

In backward time the derivative of the entropy is the negative of an integral of a square. Constancy forces the square to vanish throughout the interior. The result starts with a heat solution. To deduce rigidity for a breather one must still produce the equality. The comparison for μ assumes dimension at least two and changes the scale with time.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Paper](https://arxiv.org/abs/math/0211159) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/IntervalRigidity.lean#L161) · [Verify locally](#check-differentialgeometry) · [Code credits](#credits-differentialgeometry) · [Reading](https://ricciflow.org/threetheorems/foundations/perelman-entropy/#lean-entropy-equality) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-entropy-equality)

- Equality · [`DifferentialGeometry.RicciFlow.Entropy.wFunctionalAlong_eq_iff_soliton_equation_on_Ioo`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/IntervalRigidity.lean#L161)
- Derivative · [`DifferentialGeometry.RicciFlow.Entropy.w_rev_square`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/Monotonicity.lean#L288)
- Monotonicity · [`DifferentialGeometry.RicciFlow.Entropy.w_rev_antitone`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/Monotonicity.lean#L733)
- Monotonicity of μ · [`DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.mu_monotone`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/EntropyBounds.lean#L28)

```sh
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Variation.IntervalRigidity
```

<a name="reduced-monotonicity"></a>

### Perelman’s reduced-volume monotonicity

**Theorem in Lean** · The DifferentialGeometry contributors

Completeness at the base time and curvature bounds on regular backward time intervals give the comparison of reduced volumes at two positive backward times on a connected flow.

Hold the pole and its time fixed. As elapsed backward time increases the reduced volume cannot increase. The comparison is one part of the displayed theorem. The limit at zero and its value require a separate argument.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Paper](https://arxiv.org/abs/math/0211159) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedVolume/Monotonicity.lean#L26) · [Verify locally](#check-differentialgeometry) · [Code credits](#credits-differentialgeometry) · [Reading](https://ricciflow.org/threetheorems/foundations/reduced-volume/#lean-reduced-monotonicity) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-reduced-monotonicity)

- Complete case · [`DifferentialGeometry.RicciFlow.Perelman.redVolume_anti_of_rm`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedVolume/Monotonicity.lean#L26)
- Closed case · [`DifferentialGeometry.RicciFlow.Perelman.redVolume_anti`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedVolume/Basic.lean#L388)

```sh
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Monotonicity
```

<a name="volume-control"></a>

### Perelman’s no local collapsing theorem

**Theorem in Lean** · The DifferentialGeometry contributors

For a closed connected flow on a finite time interval, a bound on the full curvature tensor over a parabolic region gives a volume lower bound at its final time. In dimension three a second theorem uses the scalar curvature bound on the final ball alone.

Fix an upper scale. The parabolic estimate compares the volume of each controlled ball with the Euclidean power of its radius. The three-dimensional theorem gives the estimate also on smaller concentric balls. The reading proves the scalar curvature formulation in all dimensions at least two.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Paper](https://arxiv.org/abs/math/0211159) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Noncollapsing/FiniteTime.lean#L40) · [Verify locally](#check-differentialgeometry) · [Code credits](#credits-differentialgeometry) · [Reading](https://ricciflow.org/threetheorems/noncollapsing/#lean-volume-control) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-volume-control)

- Parabolic estimate · [`DifferentialGeometry.RicciFlow.Perelman.no_local_collapsing`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Noncollapsing/FiniteTime.lean#L40)
- Curvature condition · [`DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.IsRmControlled`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Noncollapsing/Defs.lean#L59)
- Scalar bound in dimension three · [`DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.strong_scalar_no_local_collapsing`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/EntropyBounds.lean#L160)
- Scalar condition · [`DifferentialGeometry.RicciFlow.Perelman.StronglyScalarKappaNoncollapsedBelowScale`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Noncollapsing/Predicates.lean#L69)

```sh
lake build DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.FiniteTime
```

## Verify locally

Start with a clean clone of the linked repository. From its root use `git checkout --detach REVISION` with the corresponding revision below. Retain the project’s own toolchain and dependency versions. A module build checks the source at that revision. The mathematical comparison with the reading remains a separate question.

<a name="check-differentialgeometry"></a>

### Checking DifferentialGeometry

`260d78bde1734eea2c25ed8b015c254d680f481f`

Use [DifferentialGeometry 1.0.0](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) with Lean 4.36.0. After checking out the revision, use `lake exe cache get` for the pinned dependencies. Each result above gives the build command for its module. See the authors’ [verification instructions](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/README.md#verification).

<a name="check-poincarelib"></a>

### Checking PoincareLib

`62db01af9388dc1d9b56b66d6674f4c09b2318a2`

Use [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture/tree/62db01af9388dc1d9b56b66d6674f4c09b2318a2) with Lean 4.33.1. Run `lake build` as in the [project instructions](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/README.md#build). For the two Poincaré endpoints, see the [independent target statements and comparator instructions](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/Comparator/README.md).

<a name="check-riemanndynamics"></a>

### Checking RiemannDynamics

`b3fa37cc0f18a23ea66b654ea3f73eb472129010`

Use [RiemannDynamics](https://github.com/will1491/RiemannDynamics/tree/b3fa37cc0f18a23ea66b654ea3f73eb472129010) with Lean 4.33.0. Follow [Li’s instructions](https://github.com/will1491/RiemannDynamics/blob/b3fa37cc0f18a23ea66b654ea3f73eb472129010/README.md#installation) and run `lake build`. The trichotomy is in `RiemannDynamics.Uniformization.Trichotomy`.

<a name="check-bryant-soliton"></a>

### Checking Bryant soliton

`ad79f5384ec03252132e5002d2eac556f2a3932b`

Use [Deecalov’s project](https://github.com/deecalov/bryant-soliton-lean/tree/ad79f5384ec03252132e5002d2eac556f2a3932b) and follow [Reproduce the theorem](https://github.com/deecalov/bryant-soliton-lean/blob/ad79f5384ec03252132e5002d2eac556f2a3932b/README.md#reproduce-the-theorem). For the geometry proof use Lean 4.33.1 and `python scripts/build_model_comparison.py --classification`. The root toolchain belongs to a separate project.

<a name="check-paperlib"></a>

### Checking PaperLib

`8391c739c56881e15eedc60678b787bd7d558f9f`

Use [PaperLib](https://github.com/google-deepmind/formal-papers/tree/8391c739c56881e15eedc60678b787bd7d558f9f) with Lean 4.37.0. See the [project instructions](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/README.md#quickstart) for the cache and builds. Inspect the axioms of the chosen declaration. The project marks certain literature inputs as assumptions. A successful build can include those assumptions.

<a name="check-tau-ceti"></a>

### Checking Tau Ceti

`234714a1a489a8e5fb9e014c0882eb7973da31ee`

Use [Tau Ceti v4.38.0-rc2](https://github.com/TauCetiProject/TauCeti/tree/234714a1a489a8e5fb9e014c0882eb7973da31ee) with the matching toolchain. See [Building one module](https://github.com/TauCetiProject/TauCeti/blob/234714a1a489a8e5fb9e014c0882eb7973da31ee/README.md#building-one-module) in this version. The release used by PaperLib differs from this one.

<a name="check-gat-stacks-lean"></a>

### Checking GAT Stacks Lean

`0419fbbb8445c8fea0a2ad78d80f56e381193842`

Use [the Bamler project](../projects/Bamler/README.md) with Lean 4.35.0-rc3 and the manifest supplied there. From the project directory run `lake build RicciFlow.Bamler.Spacetime.InteriorManifold`. The [file list and hashes](../projects/Bamler/SHA256SUMS) identify this edition.

<a name="check-sphere"></a>

### Checking the differentiable sphere theorem

This proof needs both a [Lean Eval workspace](https://github.com/leanprover/lean-eval/tree/0e093293afbe96be91504ae6e44947876d3fc84e) and the [solver’s files](https://github.com/SkidanovAlex/leaneval-deepseek/tree/896822d055dbaee35de1ca04cf46c2bf203000c9/sphere_theorem_differentiable). The submission imports `ChallengeDeps`, supplied by the workspace. Use [Lean Eval’s instructions](https://github.com/leanprover/lean-eval/blob/0e093293afbe96be91504ae6e44947876d3fc84e/README.md#L167-L295) for the comparator, independent kernel and sandbox tools.

1. In a clean checkout of Lean Eval at `0e093293afbe96be91504ae6e44947876d3fc84e`, use its pinned Lean 4.35.0-rc3. Run `lake exe lean-eval start-problem sphere_theorem_differentiable`.
2. In the new workspace use the dependencies pinned by [the original project file](https://github.com/leanprover/lean-eval/blob/0e093293afbe96be91504ae6e44947876d3fc84e/generated/sphere_theorem_differentiable/lakefile.toml). Copy only `Submission.lean` and the `Submission/` directory from the linked solver’s folder. Keep the generated challenge, its dependencies, the solution bridge and configuration unchanged.
3. Run `lake test` in the workspace with the Lean Eval tools installed. Compare with the [acceptance record](https://github.com/leanprover/lean-eval-submissions/blob/5a3a13b7df346936ef5c16dd0d6b7e8557893091/results/skidanovalex.json#L1602-L1623).

The [submitted folder](https://github.com/SkidanovAlex/leaneval-deepseek/tree/bf424267ef509f2d956f1c423e1566f89c7acb9f/sphere_theorem_differentiable) and [public edition](https://github.com/SkidanovAlex/leaneval-deepseek/tree/896822d055dbaee35de1ca04cf46c2bf203000c9/sphere_theorem_differentiable) share Git tree `47679105cc8633a4ebe5758b7fd4e63a7c23cba8`. This comparison identifies the source. Lean Eval performed the recorded verification.

## Contributors

We thank the Lean and Mathlib communities for the proof assistant, the mathematical library and their maintenance. The links above point to the authors’ projects. Each project retains its own credits, licenses and verification records.

<a name="credits-differentialgeometry"></a>

### DifferentialGeometry

The [DifferentialGeometry citation file](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/CITATION.cff) names Yuan Liao, Ziyang Qin, Jui-Hui Chung, Ayush Khaitan, Zhengyang Zhang, Hongzhou Lin, Zijian Zhang, Ligeng Zhu, Peng Lu and Bennett Chow. The team describes its [use of AI assistance](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/README.md#ai-disclaimer). Their [source notices](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/NOTICE) identify the roles of Álvaro Begué, Joseph Tooby-Smith and the Tau Ceti contributors, Ayush Khaitan and the canonical-topology contributors, and the ClassificationOfSurfaces contributors. See the [paper editions](https://ricciflow.org/threetheorems/lean-proofs/complete.html) for the authors of the separate formalizations of Hamilton’s theorem, Poincaré and geometrization.

<a name="credits-poincarelib"></a>

### PoincareLib

The [FrenzyMath and PKU@AI4Math paper](https://arxiv.org/abs/2610.08329) by Zhiyuan Zhang, Axel Delaval, Leheng Chen, Jinxuan Chen, Jie Xu, Yuxuan Liao, Jiedong Jiang, Chunlei Liu and Bin Dong describes the AI-assisted formalization following [Morgan and Tian](https://arxiv.org/abs/math/0607607). Zhang and Delaval contributed equally. Their [source record](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/MODIFICATIONS.md#poincarelib-import) identifies the [PoincareLib tree](https://github.com/frenzymath/Poincare-Conjecture/tree/432c38f2aa5a30efb13871292d17b4a3309a496a/PoincareConjecture/PoincareLib) imported into this edition.

The authors acknowledge the earlier Hamilton formalization by Bennett Chow, Yuan Liao and Ziyang Qin. For example, they adapted a tangent-section helper from [gauge removal in DifferentialGeometry](https://github.com/qinz1yang/differential-geometry/blob/1b535dd102b94cc42b107cca27059687888f08b3/DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/GaugeRemoval.lean). The analysis also draws through DifferentialGeometry on [Scott Armstrong and Julia Kempe’s De Giorgi–Nash–Moser code](https://github.com/scottnarmstrong/DeGiorgi/tree/4c1b3077d3782b24065184df4ba59501b2e56fc7). See their [file-by-file account](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/MODIFICATIONS.md) and [notices](https://github.com/frenzymath/PoincareConjecture/blob/62db01af9388dc1d9b56b66d6674f4c09b2318a2/NOTICE) for the work of the ClassificationOfSurfaces, Tau Ceti, Mathlib and other contributors.

<a name="credits-riemanndynamics"></a>

### RiemannDynamics

Will (Ziang) Li designed and formalized the proof with assistance from Claude. [Li’s account](https://github.com/will1491/RiemannDynamics/blob/b3fa37cc0f18a23ea66b654ea3f73eb472129010/README.md#collaborators) credits Yusheng Luo for mathematical advice and Ziyang Qin for Lean guidance. The proof imports the Riemann mapping theorem from [Vincent Beffara’s RMT4](https://github.com/vbeffara/RMT4) through [the version used by Li](https://github.com/will1491/RMT4/blob/7e092cd5e347a1ee01afb165dd6ab043082e0f4d/RMT4/Main.lean). The [manifest](https://github.com/will1491/RiemannDynamics/blob/b3fa37cc0f18a23ea66b654ea3f73eb472129010/lake-manifest.json) records the Mathlib and RMT4 revisions and the separate Carleson dependency of the wider project.

<a name="credits-bryant-soliton"></a>

### Bryant soliton

[Pavel Deecalov](https://github.com/deecalov/bryant-soliton-lean/blob/ad79f5384ec03252132e5002d2eac556f2a3932b/NOTICE) formalized the three-dimensional model and uniqueness result of [Simon Brendle](https://arxiv.org/abs/1202.1264). The [geometry workspace](https://github.com/deecalov/bryant-soliton-lean/blob/ad79f5384ec03252132e5002d2eac556f2a3932b/workspace.json) uses [DifferentialGeometry](https://github.com/qinz1yang/differential-geometry/tree/7a48598d35109aa99d1cc678e2724c213cdf4ff3) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The [numerical tables](https://github.com/deecalov/bryant-soliton-lean/blob/ad79f5384ec03252132e5002d2eac556f2a3932b/README.md#what-the-numerical-evidence-covers) have their own evidence and scope.

<a name="credits-paperlib"></a>

### PaperLib

[The Formal Papers Authors](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/README.md#citing) describe PaperLib as AI-generated. It uses Mathlib and a [pinned Tau Ceti release](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/lake-manifest.json). The surface argument is due to Hamilton and Chow. The [module notes](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Geometry/GeometricFlow/SurfaceRicciFlow.lean#L13-L53) cite Bennett Chow and Dan Knopf’s exposition and [Jia-Yong Wu, Er-Min Wang and Yu Zheng](https://arxiv.org/abs/0912.4775). The [proof of the estimates](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Geometry/GeometricFlow/SurfaceRicciFlow.lean#L717) is separate from the [assumed convergence statement](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Geometry/GeometricFlow/SurfaceRicciFlow.lean#L859). See the [project’s explanation of these assumptions](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/README.md#L7-L15).

<a name="credits-tau-ceti"></a>

### Tau Ceti

The [Tau Ceti project](https://github.com/TauCetiProject/TauCeti/tree/234714a1a489a8e5fb9e014c0882eb7973da31ee) describes its AI-assisted workflow. The two modules credit Axel Delaval, Zhiyuan Zhang and Leheng Chen. See the records for [normalization](https://github.com/TauCetiProject/TauCeti/pull/58747) and [transport](https://github.com/TauCetiProject/TauCeti/pull/44371). They cite Peter Topping for the change of time, Cook and Kotschwar for transport, and the FrenzyMath projects for formalization references. The cited files use Mathlib and earlier Tau Ceti modules.

<a name="credits-sphere"></a>

### Differentiable sphere theorem

We thank Simon Brendle and Richard Schoen for the sphere theorem, Christoph Böhm and Burkhard Wilking for the pinching set construction, and the NEAR AI team for the formalization with DeepSeek V4. Alexander Skidanov [submitted the proof](https://github.com/leanprover/lean-eval-submissions/issues/1936). Kim Morrison submitted [the problem to Lean Eval](https://lean-lang.org/eval/problems/sphere_theorem_differentiable/). We thank the Lean Eval authors and maintainers for the [statement](https://github.com/leanprover/lean-eval/blob/0e093293afbe96be91504ae6e44947876d3fc84e/generated/sphere_theorem_differentiable/Challenge.lean#L16-L25), [curvature definitions](https://github.com/leanprover/lean-eval/blob/0e093293afbe96be91504ae6e44947876d3fc84e/generated/sphere_theorem_differentiable/ChallengeDeps.lean#L57-L65) and verification infrastructure, and the Lean and Mathlib communities for the underlying libraries. See the public edition’s [notices](https://github.com/SkidanovAlex/leaneval-deepseek/blob/896822d055dbaee35de1ca04cf46c2bf203000c9/NOTICE) and [license](https://github.com/SkidanovAlex/leaneval-deepseek/blob/896822d055dbaee35de1ca04cf46c2bf203000c9/LICENSE).

<a name="credits-gat-stacks-lean"></a>

### GAT Stacks Lean

Bennett Chow and Peng Lu developed the [project on regular points](../projects/Bamler/README.md) with supporting code by Ayush Khaitan. The interior chart construction credits Bennett Chow with assistance from Codex. See [Earlier work](../projects/Bamler/README.md#earlier-work) for the closed-slice continuity argument by Khaitan and Chow, Peng Lu’s adaptation of Jonathan Ho’s Prékopa–Leindler proof and the De Giorgi imports in the wider project.

[Return to Ricci Flow](README.md) · [Suggest an addition or a correction](https://github.com/bennett-chow/GAT-Stacks-Lean/issues)

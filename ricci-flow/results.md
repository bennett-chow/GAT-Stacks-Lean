[GAT Stacks Lean](../README.md) · [Ricci Flow](README.md) · [Proofs by subject](https://ricciflow.org/threetheorems/lean-proofs/#lean-ricci-flow)

# Ricci Flow in Lean

When does the initial metric determine a smooth flow, and what prevents that flow from continuing? The extension argument leads to estimates on curvature. The heat kernel also measures the size of balls at two different times.

## Existence, uniqueness and extension

<a name="lean-short-time"></a>

### [Short-time existence and uniqueness](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/basic/short-time-existence-and-uniqueness.html#short-time)

**Selected results formalized in Lean**

Ziyang Qin and the DifferentialGeometry contributors

For a closed manifold of positive dimension, the flow starts smoothly at the prescribed metric. Forward uniqueness identifies any two solutions on their common interval.

The existence and uniqueness statements use joint smoothness up to the initial time, expressed in local metric coefficients.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Results in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/Existence.lean#L22) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/basic/short-time-existence-and-uniqueness.html#lean-short-time)

- [`ricci_flow_short_time_existence`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/Existence.lean#L22) in `Existence.lean`
- [`ricci_flow_forward_unique`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Extension/Restart/Basic.lean#L128) in `Basic.lean`

<a name="lean-ricci-flow-forward-uniqueness"></a>

### [Forward uniqueness for smooth Ricci flows](https://ricciflow.org/threetheorems/foundations/comparing-ricci-flows/#ricci-flow-forward-uniqueness)

**Complete Lean formalization**

Ziyang Qin and the DifferentialGeometry contributors

For jointly smooth solutions starting at the same metric, equality holds on the common half-open time interval, including the initial time.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Compact.lean#L59) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/comparing-ricci-flows/#lean-ricci-flow-forward-uniqueness)

- [`ricci_flow_forward_unique_of_joint_contMDiffOn`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Compact.lean#L59) in `Compact.lean`

<a name="lean-global-estimates"></a>

### [Bounds on curvature derivatives away from the initial time](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/basic/derivative-estimates.html#global-estimates)

**Selected results formalized in Lean**

The DifferentialGeometry contributors

On a complete flow with bounded curvature the cited estimate bounds the first two derivatives on a later time slab.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Results in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/CompactSlab.lean#L27) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/basic/derivative-estimates.html#lean-global-estimates)

- [`shi_curvature_derivative_bound_on_slab`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/CompactSlab.lean#L27) in `CompactSlab.lean`

<a name="lean-extension"></a>

### [Extension of Ricci flow in dimension three](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/basic/extension-theorem.html#extension)

**Selected results formalized in Lean**

Ziyang Qin and the DifferentialGeometry contributors

The Lean theorem assumes dimension three. A uniform bound on the curvature tensor of the solution gives an extension past the finite terminal time.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Results in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Extension/Maximal/Time.lean#L128) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/basic/extension-theorem.html#lean-extension)

- [`extends_of_rmBounded`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Extension/Maximal/Time.lean#L128) in `Time.lean`

<a name="lean-extension-criterion"></a>

### [Extension of Ricci flow in dimension three](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/basic/long-time-existence-and-finite-time-singularities.html#extension)

**Selected results formalized in Lean**

Ziyang Qin and the DifferentialGeometry contributors

The Lean theorem assumes dimension three. A uniform bound on the curvature tensor of the solution gives an extension past the finite terminal time.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Results in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Extension/Maximal/Time.lean#L128) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/basic/long-time-existence-and-finite-time-singularities.html#lean-extension-criterion)

- [`extends_of_rmBounded`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Extension/Maximal/Time.lean#L128) in `Time.lean`

## Surfaces

<a name="lean-curvature-rate"></a>

### [Approach to round curvature on the sphere](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/surfaces/topics/positive-sphere.html#statement)

**Selected results formalized in Lean**

Ziyang Qin and the DifferentialGeometry contributors

For a maximal unnormalized flow of finite lifetime with positive initial curvature, the rescaled scalar curvature converges uniformly to two. Smooth convergence of the metrics requires further estimates.

The second declaration assumes a potential, derivative decay, a family of diffeomorphisms and a rescaled lower bound. Its conclusion concerns the pulled-back metrics. The return to the original metrics is a further step.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Results in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Thurston/SurfaceIsometryInvariantRoundMetric.lean#L92) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/surfaces/topics/positive-sphere.html#lean-curvature-rate)

- [`surfaceFlow_scalar_curvature_rate`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Thurston/SurfaceIsometryInvariantRoundMetric.lean#L92) in `SurfaceIsometryInvariantRoundMetric.lean`
- [`surfaceFlow_gauge_limit_round`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionTwo/SurfaceGaugeLimitRoundMetric.lean#L582) in `SurfaceGaugeLimitRoundMetric.lean`

<a name="lean-positive-restart"></a>

### [The step after curvature becomes positive](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/surfaces/topics/arbitrary-sphere.html#statement)

**Selected results formalized in Lean**

Ziyang Qin and the DifferentialGeometry contributors

The estimate starts with positive curvature on a maximal flow of finite lifetime. To use it for arbitrary initial data one must first prove eventual positivity and restart the flow.

The cited result assumes a finite maximal lifetime for the unnormalized flow. The passage to that flow and its normalization is part of the geometric argument.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Results in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Thurston/SurfaceIsometryInvariantRoundMetric.lean#L92) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/riemannian-geometry/ricci-flow/surfaces/topics/arbitrary-sphere.html#lean-positive-restart)

- [`surfaceFlow_scalar_curvature_rate`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/Thurston/SurfaceIsometryInvariantRoundMetric.lean#L92) in `SurfaceIsometryInvariantRoundMetric.lean`

## Heat kernels and pointed entropy

<a name="lean-nash"></a>

### [Pointed Nash entropy](https://ricciflow.org/threetheorems/foundations/perelman-entropy/first-entropy.html#nash)

**Definition in Lean**

Bennett Chow and Peng Lu

At positive age the mean of the heat kernel potential minus half the dimension gives the pointed Nash entropy. The reading sets its value at age zero separately.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI) · [Paper](https://arxiv.org/abs/2008.07093) · [Definition in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Entropy/Nash.lean#L73) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#project-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/perelman-entropy/first-entropy.html#lean-nash)

- [`pointedNashEntropy`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Entropy/Nash.lean#L73) in `Nash.lean`
- [`pointedNashEntropy_eq_integral_potential`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Entropy/NashBasepoint.lean#L105) in `NashBasepoint.lean`

<a name="lean-localized"></a>

### [Bamler’s localized score estimates](https://ricciflow.org/threetheorems/foundations/perelman-entropy/estimates-score.html#localized)

**Complete Lean formalization**

Bennett Chow and Peng Lu

For the heat kernel of a closed connected flow in positive dimension, the score moments on a set depend on its probability. The two second-moment bounds distinguish one direction from the full gradient.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI) · [Paper](https://arxiv.org/abs/2008.07093) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Score/CanonicalSource.lean#L248) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#project-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/perelman-entropy/estimates-score.html#lean-localized)

- [`canonical_kernel_gradient_moments`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Score/CanonicalSource.lean#L248) in `CanonicalSource.lean`

<a name="lean-final"></a>

### [Volume at the pole](https://ricciflow.org/threetheorems/foundations/perelman-entropy/estimates-balls.html#final)

**Complete Lean formalization**

Bennett Chow and Peng Lu

For a closed connected flow in positive dimension with its evolving heat kernel, a scalar curvature bound on the final ball gives the lower volume bound in terms of pointed Nash entropy.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI) · [Paper](https://arxiv.org/abs/2008.07093) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Volume/NoncollapseInterval.lean#L59) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#project-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/perelman-entropy/estimates-balls.html#lean-final)

- [`volume_ball_ge_entropy_of_scalar_le_on`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Volume/NoncollapseInterval.lean#L59) in `NoncollapseInterval.lean`
- [`noncollapseVolumeConstant_lt_one`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Volume/NoncollapseInterval.lean#L35) in `NoncollapseInterval.lean`

<a name="lean-earlier"></a>

### [Volume at a heat center](https://ricciflow.org/threetheorems/foundations/perelman-entropy/estimates-balls.html#earlier)

**Complete Lean formalization**

Bennett Chow and Peng Lu

For a closed connected flow in positive dimension with its heat kernel, the scalar lower bound belongs to the earlier slice. The second moment condition locates a ball there. Its volume bound has twice the square root in the exponent.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI) · [Paper](https://arxiv.org/abs/2008.07093) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Volume/CenterInterval.lean#L143) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#project-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/perelman-entropy/estimates-balls.html#lean-earlier)

- [`IsHnCenter.volume_lower_bound_source_on`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Volume/CenterInterval.lean#L143) in `CenterInterval.lean`
- [`centerVolumeScalarCoefficient`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Volume/CenterInterval.lean#L47) in `CenterInterval.lean`
- [`IsEvolvingHeatKernelOn.exists_isHnCenter`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Variance/IntervalEstimates.lean#L194) in `IntervalEstimates.lean`

<a name="lean-height"></a>

### [Heat kernel height at the full age](https://ricciflow.org/threetheorems/foundations/perelman-entropy/estimates-height.html#height)

**Selected results formalized in Lean**

Bennett Chow and Peng Lu

A scalar lower bound throughout the time interval gives the height bound with the polynomial factor and the entropy at age h.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI) · [Paper](https://arxiv.org/abs/2008.07093) · [Results in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Entropy/NashUniformInterval.lean#L145) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#project-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/perelman-entropy/estimates-height.html#lean-height)

- [`kernel_le_source_entropy_normalized_polynomial_on`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Entropy/NashUniformInterval.lean#L145) in `NashUniformInterval.lean`

<a name="lean-pair"></a>

### [The logarithmic gradient at the later pole](https://ricciflow.org/threetheorems/foundations/perelman-entropy/estimates-kernel.html#pair)

**Selected results formalized in Lean**

Bennett Chow and Peng Lu

The estimate bounds the gradient divided by the kernel in terms of the time gap and pointed entropy. The constants differ from those in this pair of inequalities.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI) · [Paper](https://arxiv.org/abs/2008.07093) · [Results in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Kernel/NashLogGradientInterval.lean#L86) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#project-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/perelman-entropy/estimates-kernel.html#lean-pair)

- [`kernel_gradient_div_le_entropy_normalized_of_scalar_lower_slab_on`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Kernel/NashLogGradientInterval.lean#L86) in `NashLogGradientInterval.lean`

<a name="lean-inequality"></a>

### [Bamler’s Poincaré inequalities](https://ricciflow.org/threetheorems/foundations/perelman-entropy/estimates-poincare.html#inequality)

**Complete Lean formalization**

Bennett Chow and Peng Lu

For the conjugate heat probability, the two bounds use the same constant. Apply the zero-mean bound to the function minus its mean. The source also gives the constants for powers one and two.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI) · [Paper](https://arxiv.org/abs/2008.07093) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Analysis/Heat/Evolving/LpPoincareAllDimensions.lean#L84) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#project-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/perelman-entropy/estimates-poincare.html#lean-inequality)

- [`ricciFlow_lp_poincare_power_continuous_all_dimensions`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Analysis/Heat/Evolving/LpPoincareAllDimensions.lean#L84) in `LpPoincareAllDimensions.lean`
- [`kernel_lp_poincare_power_continuous_of_mean_zero_all_dimensions`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Analysis/Heat/Evolving/LpPoincareAllDimensions.lean#L64) in `LpPoincareAllDimensions.lean`
- [`poincareLpContinuousConstant_one`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Analysis/Heat/Evolving/LpPoincareContinuous.lean#L50) in `LpPoincareContinuous.lean`
- [`poincareLpContinuousConstant_two`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Analysis/Heat/Evolving/LpPoincareContinuous.lean#L55) in `LpPoincareContinuous.lean`

<a name="lean-hypercontractivity"></a>

### [Hypercontractivity along Ricci flow](https://ricciflow.org/threetheorems/foundations/perelman-entropy/estimates-powers.html#hypercontractivity)

**Complete Lean formalization**

Bennett Chow and Peng Lu

With the conjugate heat measures at the two ages, the ratio of the ages controls the change of exponent. The proof allows signed heat solutions and nonnegative subsolutions.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI) · [Paper](https://arxiv.org/abs/2008.07093) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Analysis/Heat/Evolving/HypercontractivityInterval.lean#L37) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#project-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/perelman-entropy/estimates-powers.html#lean-hypercontractivity)

- [`conjugateKernel_hypercontractivity_backwards_on`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Analysis/Heat/Evolving/HypercontractivityInterval.lean#L37) in `HypercontractivityInterval.lean`

<a name="lean-curvature-scale"></a>

### [The curvature radius](https://ricciflow.org/threetheorems/foundations/perelman-entropy/first-cylinder.html#curvature-scale)

**Definition in Lean**

Bennett Chow and Peng Lu

The spatial ball uses the metric at the center time. The time window is intersected with the times on which the flow exists.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI) · [Paper](https://arxiv.org/abs/2008.07093) · [Definition in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Regularity/CurvatureRadius.lean#L41) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#project-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/perelman-entropy/first-cylinder.html#lean-curvature-scale)

- [`curvatureRadius`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Regularity/CurvatureRadius.lean#L41) in `CurvatureRadius.lean`
- [`IsCurvatureRadius`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Regularity/CurvatureRadius.lean#L35) in `CurvatureRadius.lean`

<a name="lean-small-scale-entropy"></a>

### [Improvement of pointed entropy at smaller scales](https://ricciflow.org/threetheorems/foundations/perelman-entropy/first-converse.html#theorem)

**Complete Lean formalization**

Bennett Chow and Peng Lu

For a closed connected flow with its evolving heat kernel, a curvature bound on the backward cylinder and an entropy lower bound give entropy arbitrarily close to zero from below at a smaller scale.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI) · [Paper](https://arxiv.org/abs/2008.07093) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Regularity/EntropyScaleModels.lean#L46) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#project-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/perelman-entropy/first-converse.html#lean-small-scale-entropy)

- [`exists_continuous_entropy_small_scale_of_dimension`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/RicciFlow/Bamler/Regularity/EntropyScaleModels.lean#L46) in `EntropyScaleModels.lean`

## Rigidity of hyperbolic pieces

<a name="lean-rigidity"></a>

### [Mostow–Prasad rigidity](https://ricciflow.org/threetheorems/foundations/hyperbolic-model-rigidity/core-isometry.html#rigidity)

**Selected results formalized in Lean**

The DifferentialGeometry contributors, including Yuan Liao and Ziyang Qin

The Lean theorem takes a homotopy equivalence of complete finite-volume hyperbolic three-manifolds with the same curvature to a unique isometry in its homotopy class. The reading obtains the homotopy equivalence from the compact cores.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Results in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Hyperbolic/MostowPrasadRigidity.lean#L47) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/hyperbolic-model-rigidity/core-isometry.html#lean-rigidity)

- [`mostow_prasad`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Hyperbolic/MostowPrasadRigidity.lean#L47) in `MostowPrasadRigidity.lean`
- [`mostow_prasad_rigidity`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Hyperbolic/MostowRigidity.lean#L399) in `MostowRigidity.lean`

## Earlier work

See the [DifferentialGeometry contributors](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/CITATION.cff) and [source notices](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/NOTICE). The library builds on Mathlib. The source links identify the precise revision.

Richard Bamler proved the heat kernel estimates. Bennett Chow and Peng Lu contributed the Lean project. Peng Lu formalized the [evolving heat kernel](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/Parametrix/README.md) and adapted Jonathan Ho’s Prékopa–Leindler argument. The [project credits](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/README.md#earlier-work) trace this adaptation and the rescaling calculation to their sources. The estimates concern the evolving heat kernel of the given flow.

We thank the Lean and Mathlib communities and the maintainers of these libraries. See [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/).

## Verify locally

Each link identifies a source revision. In a fresh checkout with Git and Elan, use the recorded toolchain and dependencies. Choose the module containing the declaration above. These are instructions for reproducing a build. This guide reports no new build or kernel check.

### differential-geometry

```sh
git clone https://github.com/qinz1yang/differential-geometry.git
cd differential-geometry
git checkout --detach 260d78bde1734eea2c25ed8b015c254d680f481f
lake exe cache get
lake build +DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.Existence
lake build +DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Restart.Basic
lake build +DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Compact
lake build +DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.CompactSlab
lake build +DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Maximal.Time
lake build +DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Thurston.SurfaceIsometryInvariantRoundMetric
lake build +DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceGaugeLimitRoundMetric
lake build +DifferentialGeometry.Geometry.Hyperbolic.MostowPrasadRigidity
lake build +DifferentialGeometry.Geometry.Hyperbolic.MostowRigidity
```

### BamlerI

The [source edition](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/BamlerI/README.md) includes the source hashes and dependency information.

```sh
git clone https://github.com/bennett-chow/GAT-Stacks-Lean.git
cd GAT-Stacks-Lean
git checkout --detach 846d224ca8169c2bec0afbc5000ed096e340b6f0
cd projects/BamlerI
lake build +RicciFlow.Bamler.Entropy.Nash
lake build +RicciFlow.Bamler.Entropy.NashBasepoint
lake build +RicciFlow.Bamler.Score.CanonicalSource
lake build +RicciFlow.Bamler.Volume.NoncollapseInterval
lake build +RicciFlow.Bamler.Volume.CenterInterval
lake build +RicciFlow.Bamler.Variance.IntervalEstimates
lake build +RicciFlow.Bamler.Entropy.NashUniformInterval
lake build +RicciFlow.Bamler.Kernel.NashLogGradientInterval
lake build +RicciFlow.Analysis.Heat.Evolving.LpPoincareAllDimensions
lake build +RicciFlow.Analysis.Heat.Evolving.LpPoincareContinuous
lake build +RicciFlow.Analysis.Heat.Evolving.HypercontractivityInterval
lake build +RicciFlow.Bamler.Regularity.CurvatureRadius
lake build +RicciFlow.Bamler.Regularity.EntropyScaleModels
```

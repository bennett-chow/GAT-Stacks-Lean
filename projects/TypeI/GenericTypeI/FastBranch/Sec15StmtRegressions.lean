/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section15
public import GenericTypeI.FastBranch.PropTest
public import GenericTypeI.Defs.SlowBranch
public import DifferentialGeometry.Geometry.Metric.Product.Completeness
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Regression checks for the repaired Section 15 statements

This file pins the repairs of `Marking.lean` and `Section15.lean`:

* `IsTargetTensionFieldCyl` varies the Dirichlet energy against the Riemannian volume
  measure of the source metric, not the Gaussian measure;
* `FastIsHarmonicMapHeatFlow` has a time-dependent frame inside each time slice, evolves the
  target-to-reference map with tension `τ_{Q₁,Q₀}`, and is restricted to `[S, KS]`;
* `seededRemainder` uses the time-`S` time-translation coefficient of the comparison;
* `initialScalarRemainder` is the `θ`-adjusted second scalar measurement at normalized time `S`;
* `ProductHeatKernel.integrable` controls the off-diagonal kernel `kernel t x y`;
* `PropFixedSourceExclusionStatement` carries the explicit hypothesis `L.tensor ≠ 0`.

The first-variation identity of the tension field is analytic; the last section records the
standard energy-criticality form and the one-dimensional Gaussian-weight computation that
distinguishes the unweighted tension from the Gaussian-weighted one.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.SpaceOfMetrics
open scoped ENNReal Topology BigOperators Manifold ContDiff RealInnerProductSpace

namespace GenericTypeI

universe u

/-- Unfolding of the repaired cylinder tension-field predicate: the frame is orthonormal for
the source metric and the field is the classical chart-tension vector. -/
theorem isTargetTensionFieldCyl_unfold
    (g_src g_tgt : SmoothRiemannianMetric CylinderModel Cylinder)
    (frame : (p : Cylinder) → Fin 3 → TangentSpace CylinderModel p)
    (φ : Cylinder → Cylinder)
    (tau : (p : Cylinder) → TangentSpace CylinderModel (φ p)) :
    IsTargetTensionFieldCyl g_src g_tgt frame φ tau ↔
      ((∀ (p : Cylinder) (i j : Fin 3),
          g_src.inner p (frame p i) (frame p j) = if i = j then 1 else 0) ∧
        ∀ p : Cylinder, tau p = cylinderTensionVecGen g_src g_tgt φ p) := by
  rfl

/-- The concrete cylinder chart tension agrees with the generic `tensionVecGen` of
`GenericTypeI.Defs.SlowBranch`; both are the same coordinate formula. -/
theorem cylinderTensionVecGen_eq_tensionVecGen
    (g_src g_tgt : SmoothRiemannianMetric CylinderModel Cylinder)
    (φ : Cylinder → Cylinder) (p : Cylinder) :
    cylinderTensionVecGen g_src g_tgt φ p = tensionVecGen g_src g_tgt φ p := by
  rfl

/-- The identity form of the chart-tension equivalence: for an orthonormal frame, the cylinder
tension field of the identity is zero exactly when `tensionVecGen g g id` is zero. -/
theorem isTargetTensionFieldCyl_identity_iff
    (g : SmoothRiemannianMetric CylinderModel Cylinder)
    (frame : (p : Cylinder) → Fin 3 → TangentSpace CylinderModel p)
    (hframe : ∀ (p : Cylinder) (i j : Fin 3),
      g.inner p (frame p i) (frame p j) = if i = j then 1 else 0) :
    IsTargetTensionFieldCyl g g frame (id : Cylinder → Cylinder) 0 ↔
      tensionVecGen g g (id : Cylinder → Cylinder) = 0 := by
  rw [isTargetTensionFieldCyl_unfold]
  constructor
  · rintro ⟨_, h⟩
    funext p
    have hp := h p
    rw [cylinderTensionVecGen_eq_tensionVecGen] at hp
    simpa using hp.symm
  · intro h
    refine ⟨hframe, ?_⟩
    intro p
    have hp : tensionVecGen g g (id : Cylinder → Cylinder) p = 0 := by
      rw [h]
      rfl
    rw [cylinderTensionVecGen_eq_tensionVecGen, hp]
    rfl

/-- Unfolding of the repaired harmonic-map heat-flow predicate: the frame and tension are
quantified inside each `s ∈ [S, KS]`, the source metric of the tension is the target chart
metric `Q₁ s`, and the target metric is `Q₀ s`. -/
theorem fastIsHarmonicMapHeatFlow_unfold
    (S K : ℝ) (Q0 Q1 : ℝ → SmoothRiemannianMetric CylinderModel Cylinder)
    (V0 V1 : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (u : ℝ → Cylinder → Cylinder) :
    FastIsHarmonicMapHeatFlow S K Q0 Q1 V0 V1 u ↔
      (∀ s ∈ Set.Icc S (K * S),
        ∃ (frame : (p : Cylinder) → Fin 3 → TangentSpace CylinderModel p)
          (tau : (p : Cylinder) → TangentSpace CylinderModel (u s p)),
          IsTensionField (Q1 s) (Q0 s) frame (u s) tau ∧
          ∀ p : Cylinder, HasMFDerivAt 𝓘(ℝ, ℝ) CylinderModel (fun s' : ℝ => u s' p) s
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (tau p + mfderiv (I := CylinderModel) (I' := CylinderModel) (u s) p (V1 s p)
                - V0 s (u s p)))) := by
  rfl

/-- The off-diagonal integrability field of `ProductHeatKernel`, recovered for every
observation point `x` and positive time. -/
theorem productHeatKernel_integrable_offDiagonal (P : ProductHeatKernel)
    {t : ℝ} (ht : 0 < t) (x : Cylinder) :
    Integrable (fun y : Cylinder => P.kernel t x y) cylinderGaussianMeasure :=
  P.integrable t ht x

/-- Unfolding of the scalar Duhamel integral: the scalar kernel `P.kernel` enters the
integrand at `kernel (t - u) x y`. -/
theorem productHeatDuhamel_unfold (P : ProductHeatKernel) (F : ℝ → Cylinder → ℝ)
    (t : ℝ) (x : Cylinder) :
    productHeatDuhamel P F t x =
      ∫ u in Set.Ioc (0 : ℝ) t,
        ∫ y, P.kernel (t - u) x y * F u y ∂cylinderGaussianMeasure := by
  rfl

/-- Unfolding of the `TS²` product-heat operator: it is explicitly
`Δ_S v - (x/2)∂_x v + B v + F`, with the sphere rough Laplacian and the axial drift as separate
terms; it is not the full three-dimensional rough Laplacian. -/
theorem productHeatTensorComponent_unfold (P : ProductHeatKernel)
    (F v : ℝ → CylinderTensor 1) (t : ℝ) (x : Cylinder)
    (slot : Fin 1 → TangentSpace CylinderModel x) :
    productHeatTensorComponent P F v t x slot =
      sphereRoughLaplacianComponent (v t) x slot + axialDriftComponent (v t) x slot +
        P.B * (v t x) slot + (F t x) slot := by
  rfl

/-- Unfolding of `seededScalarRemainder`: the scalar coefficient is evaluated at the seeded
time `S` on the reference chart pullback and the comparison pullback. -/
theorem seededScalarRemainder_unfold {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] {X : CylinderExponents}
    {L : Marking X (M := M)} (S : ℝ)
    (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
    (w w' : MarkedWitness X L)
    (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t))
    (gamma : ℝ) :
    seededScalarRemainder S χ hχ w w' comp gamma =
      |Real.exp (-S) *
          timeTranslationCoeff χ hχ
            (witnessChartPullbackAt w S)
            (scaleMetric (Real.exp S) (Real.exp_pos S) (comp.pulledBack S)) / gamma
        - w.functionals.time
          (fastSecant (normalizedInitial w) (normalizedInitial w') gamma)| := by
  rfl

/-- Unfolding of `seededTensorRemainder`: the Gaussian `L²` residual of the normalized cutoff
shape tensor `e^{-λS} v(S)/γ` against `shapeLimitTensor`. -/
theorem seededTensorRemainder_unfold {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] {X : CylinderExponents}
    {L : Marking X (M := M)} (S lam c_b : ℝ)
    (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
    (w w' : MarkedWitness X L)
    (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t))
    (gamma : ℝ) :
    seededTensorRemainder S lam c_b χ hχ w w' comp gamma =
      let Q := witnessChartPullbackAt w S
      let G := scaleMetric (Real.exp S) (Real.exp_pos S) (comp.pulledBack S)
      let h := fastSecant (normalizedInitial w) (normalizedInitial w') gamma
      l2NormTensor ((Real.exp (-(lam * S)) / gamma) • cutoffShapeTensor χ hχ Q G
        - shapeLimitTensor L.kind (w.functionals.shape h) c_b) := by
  rfl

/-- Unfolding of `seededRemainder`: the sum of the scalar and Gaussian `L²` tensor residuals of
`eq:proper-seeded`. -/
theorem seededRemainder_unfold {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] {X : CylinderExponents}
    {L : Marking X (M := M)} (S lam c_b : ℝ)
    (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
    (w w' : MarkedWitness X L)
    (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t))
    (gamma : ℝ) :
    seededRemainder S lam c_b χ hχ w w' comp gamma =
      seededScalarRemainder S χ hχ w w' comp gamma
        + seededTensorRemainder S lam c_b χ hχ w w' comp gamma := by
  rfl

/-- Unfolding of `initialScalarRemainder`: includes the `+ 𝓣_b(h)` and `- Λ_b(h)` terms in
`cor:initial-synchronous-observations` after division by `γ`. -/
theorem initialScalarRemainder_unfold {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] {X : CylinderExponents}
    {L : Marking X (M := M)} (T : ScalarTestPair)
    (κ : ClockPerturbation T) (S lam : ℝ) (w w' : MarkedWitness X L)
    (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t)) (γ : ℝ) :
    initialScalarRemainder T κ S lam w w' comp γ =
      let Q : SmoothRiemannianMetric CylinderModel Cylinder := witnessChartPullbackAt w S
      let G : SmoothRiemannianMetric CylinderModel Cylinder :=
        scaleMetric (Real.exp S) (Real.exp_pos S) (comp.pulledBack S)
      let h : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
        fastSecant (normalizedInitial w) (normalizedInitial w') γ
      |Real.exp (-S) * scalarTestFunctional T.rho Q G / γ + w.functionals.time h|
        + |Real.exp (-(lam * S)) *
            (scalarTestFunctional T.psiNormalized Q G
              - thetaFromClock T κ * scalarTestFunctional T.rho Q G) / γ
          - w.functionals.shape h| := by
  rfl

/-- Unfolding of `axialExpansionRemainder`: the Gaussian `L²` norm of
`(v(s) - a(s) X(s)) / (γ e^{λs}) - 𝒱_b(h)`. -/
theorem axialExpansionRemainder_unfold {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] {X : CylinderExponents}
    {L : Marking X (M := M)} (s lam c_b : ℝ)
    (χ : Cylinder → ℝ) (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
    (Xhom : ℝ → CylinderTensor 2) (w w' : MarkedWitness X L)
    (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t)) (γ : ℝ) :
    axialExpansionRemainder s lam c_b χ hχ Xhom w w' comp γ =
      let Q := witnessChartPullbackAt w s
      let G := scaleMetric (Real.exp s) (Real.exp_pos s) (comp.pulledBack s)
      let h := fastSecant (normalizedInitial w) (normalizedInitial w') γ
      let a := timeTranslationCoeff χ hχ Q G
      let v := cutoffShapeTensor χ hχ Q G
      l2NormTensor ((Real.exp (-(lam * s)) / γ) • (v - a • Xhom s)
        - shapeLimitTensor L.kind (w.functionals.shape h) c_b) := by
  rfl

/-- Unfolding of `sliceScalarMeasurementMax`. -/
theorem sliceScalarMeasurementMax_unfold {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] {X : CylinderExponents}
    {L : Marking X (M := M)} (T : ScalarTestPair) (s : ℝ) (w w' : MarkedWitness X L)
    (comp : HarmonicComparisonMap (fun t : ℝ => w.flow.base.metric t)
      (fun t : ℝ => w'.flow.base.metric t)) :
    sliceScalarMeasurementMax T s w w' comp =
      let Q := witnessChartPullbackAt w s
      let G := scaleMetric (Real.exp s) (Real.exp_pos s) (comp.pulledBack s)
      max |scalarTestFunctional T.rho Q G| |scalarTestFunctional T.psi Q G| := by
  rfl

/-- At `b = 0`, `shiftedChartPullback w S 0` agrees definitionally with
`witnessChartPullbackAt w S`. -/
theorem shiftedChartPullback_zero {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] {X : CylinderExponents} {L : Marking X (M := M)}
    (w : MarkedWitness X L) (S : ℝ) :
    shiftedChartPullback w S 0 = witnessChartPullbackAt w S := by
  simp [shiftedChartPullback, witnessChartPullbackAt, chartPullback,
    rescaledMetric, rescaledTime]

/-- Characterization of `IsChartClockPerturbation` at `b = 0`. -/
theorem isChartClockPerturbation_zero_iff {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] {X : CylinderExponents} {L : Marking X (M := M)}
    {T : ScalarTestPair} (w : MarkedWitness X L) (S : ℝ) (κ : ClockPerturbation T) :
    IsChartClockPerturbation w S 0 κ ↔
      ∀ p : Cylinder, HasDerivAt (fun c : ℝ => shiftedScalarCurvature w S c p) (κ.kappa p) 0 := by
  unfold IsChartClockPerturbation
  constructor
  · intro ⟨_, _, h0⟩
    exact h0 rfl
  · intro h0
    refine ⟨by norm_num, fun hne => (hne rfl).elim, fun _ => h0⟩

/-- Characterization of `IsChartClockPerturbation` when `b ≠ 0`. -/
theorem isChartClockPerturbation_ne_zero_iff {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] {X : CylinderExponents} {L : Marking X (M := M)}
    {T : ScalarTestPair} (w : MarkedWitness X L) {S b : ℝ} (hb : b ≠ 0)
    (κ : ClockPerturbation T) :
    IsChartClockPerturbation w S b κ ↔
      |b| ≤ 1 / 4 ∧
      ∀ p : Cylinder,
        κ.kappa p = (shiftedScalarCurvature w S b p - shiftedScalarCurvature w S 0 p) / b := by
  unfold IsChartClockPerturbation
  constructor
  · intro ⟨h1, hne, _⟩
    exact ⟨h1, hne hb⟩
  · intro ⟨h1, hne⟩
    exact ⟨h1, fun _ => hne, fun h0 => (hb h0).elim⟩

/-- Sanity check for `b = 0`: when `shiftedScalarCurvature w S c p` has derivative `-1` at
`c = 0` (matching the shrinking round cylinder `g(t) = (1 - t) ḡ`, where
`R((1 + c) ḡ) = (1 + c)⁻¹`), the constant clock perturbation `κ ≡ -1` is valid and satisfies
`IsChartClockPerturbation w S 0 κ` and `thetaFromClock T κ = 0`. -/
theorem isChartClockPerturbation_zero_nonvacuous {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] {X : CylinderExponents} {L : Marking X (M := M)}
    (T : ScalarTestPair) (w : MarkedWitness X L) (S : ℝ)
    (hderiv : ∀ p : Cylinder,
      HasDerivAt (fun c : ℝ => shiftedScalarCurvature w S c p) (-1) 0) :
    ∃ κ : ClockPerturbation T,
      IsChartClockPerturbation w S 0 κ ∧ thetaFromClock T κ = 0 := by
  let : MeasurableSpace CylinderSphere := borel CylinderSphere
  let : BorelSpace CylinderSphere := ⟨rfl⟩
  have : IsFiniteMeasure cylinderGaussianMeasure :=
    ⟨by rw [cylinderGaussianMeasure_univ]; exact ENNReal.one_lt_top⟩
  have hrho : (∫ p, T.rho p * (-1 : ℝ) ∂cylinderGaussianMeasure) = -1 := by
    have hneg : (fun p : Cylinder => T.rho p * (-1 : ℝ)) = fun p => -T.rho p := by
      funext p; ring
    rw [hneg, integral_neg, T.rho_mass]
  let κ : ClockPerturbation T :=
    { kappa := fun _ => -1
      kappa_smooth := contMDiff_const
      rho_moment_ne_zero := by rw [hrho]; norm_num }
  refine ⟨κ, (isChartClockPerturbation_zero_iff w S κ).mpr hderiv, ?_⟩
  unfold thetaFromClock
  have hψint : (∫ p, T.psiNormalized p * κ.kappa p ∂cylinderGaussianMeasure) = 0 := by
    have h1 : (fun p : Cylinder => T.psiNormalized p * (-1 : ℝ)) =
        fun p => -(T.psiNormalized p) := by
      funext p; ring
    change (∫ p, T.psiNormalized p * (-1 : ℝ) ∂cylinderGaussianMeasure) = 0
    rw [h1, integral_neg, integral_psiNormalized T, neg_zero]
  rw [hψint, zero_div]

/-- Concrete model derivative on the scaled round cylinder:
`c ↦ R((1 + c) ḡ)(p) = (1 + c)⁻¹` has derivative `-1` at `c = 0`. -/
theorem roundCylinder_scaleMetric_hasDerivAt (p : Cylinder) :
    HasDerivAt
      (fun c : ℝ => if hc : 0 < 1 + c then
        metricScalarAt (I := CylinderModel) (M := Cylinder)
          (scaleMetric (1 + c) hc cylinderMetric) p else 0)
      (-1) 0 := by
  have hcongr : (fun c : ℝ => if hc : 0 < 1 + c then
      metricScalarAt (I := CylinderModel) (M := Cylinder)
        (scaleMetric (1 + c) hc cylinderMetric) p else 0) =ᶠ[𝓝 (0 : ℝ)]
      (fun c : ℝ => (1 + c)⁻¹) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with c hc
    rw [Set.mem_Ioi] at hc
    have hc' : 0 < 1 + c := by linarith
    simp only [hc', ↓reduceDIte, metricScalarAt_scaleMetric]
    have hcyl : metricScalarAt (I := CylinderModel) (M := Cylinder) cylinderMetric p = 1 := by
      change metricScalarAt (I := CylinderModel) (M := Cylinder)
        (DifferentialGeometry.Geometry.Metric.roundCylinderMetric
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p = 1
      rw [DifferentialGeometry.Geometry.Curvature.metricScalarAt_roundCylinder]
      norm_num
    rw [hcyl, mul_one]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun t : ℝ => -((1 + t)⁻¹)) (𝓝[≠] (0 : ℝ)) (𝓝 (-1)) := by
    have h1 : Tendsto (fun t : ℝ => -((1 + t)⁻¹)) (𝓝 (0 : ℝ)) (𝓝 (-((1 + (0 : ℝ))⁻¹))) :=
      ((tendsto_const_nhds.add tendsto_id).inv₀ (by norm_num)).neg
    simpa using h1.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ≠ 0 ∧ 1 + t ≠ 0 := by
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht hne0
    rw [Set.mem_Ioi] at ht
    exact ⟨hne0, by linarith⟩
  filter_upwards [hne] with t ⟨ht0, ht1⟩
  simp only [zero_add, smul_eq_mul]
  field_simp [ht0, ht1]
  ring

/-- Unfolding of `PropFixedSourceExclusionStatement`: the nonzero-tensor hypothesis `_hv` is an
explicit universal hypothesis, so the statement is not silently vacuous for markings with no
witness. -/
theorem propFixedSourceExclusion_unfold :
    PropFixedSourceExclusionStatement.{u} ↔
      (∀ (M : Type u) [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
        [ConnectedSpace M],
        letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
          IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
            (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
        letI : MeasurableSpace M := borel M
        letI : BorelSpace M := ⟨rfl⟩
        ∀ (X : CylinderExponents)
          (L : Marking X (M := M))
          (_hv : L.tensor ≠ 0) (w : MarkedWitness X L),
          ¬ ∃ (w_i : ℕ → MarkedWitness X L) (Li : ℕ → ℝ),
            IsSourceSequence X L w w_i Li) := by
  rfl

/-- The projection of the deck-orbit chart-injectivity field on the used tube. -/
theorem stoppedChartData_chart0_inj {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] {X : CylinderExponents}
    {L : Marking X (M := M)}
    {w w' : MarkedWitness X L} {gamma ctrim : ℝ} {eta : ℝ → ℝ}
    (D : StoppedChartData X L w w' gamma ctrim eta) :
    ∀ s ∈ Set.Icc D.S D.F, ∀ p q : Cylinder,
      |axial p| ≤ ctrim * D.S ^ X.m → |axial q| ≤ ctrim * D.S ^ X.m →
        w.chart s p = w.chart s q → p = q ∨ p = L.kind.deck q :=
  D.chart0_inj_on_tube

/-- The projection of the target-chart deck-orbit injectivity field on the used tube. -/
theorem stoppedChartData_chart1_inj {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] {X : CylinderExponents}
    {L : Marking X (M := M)}
    {w w' : MarkedWitness X L} {gamma ctrim : ℝ} {eta : ℝ → ℝ}
    (D : StoppedChartData X L w w' gamma ctrim eta) :
    ∀ s ∈ Set.Icc D.S D.F, ∀ p q : Cylinder,
      |axial p| ≤ ctrim * D.S ^ X.m → |axial q| ≤ ctrim * D.S ^ X.m →
        w'.chart s p = w'.chart s q → p = q ∨ p = L.kind.deck q :=
  D.chart1_inj_on_tube

/-- The projection of the deck-orbit `xi_unique` field on the used tube. -/
theorem stoppedChartData_xi_unique {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] {X : CylinderExponents}
    {L : Marking X (M := M)}
    {w w' : MarkedWitness X L} {gamma ctrim : ℝ} {eta : ℝ → ℝ}
    (D : StoppedChartData X L w w' gamma ctrim eta) :
    ∀ s ∈ Set.Icc D.S D.F, ∀ p_mark : M, w.mark_point = some p_mark →
      ∀ z0 z0' z1 z1' : Cylinder,
        w.chart s z0 = p_mark → |axial z0| ≤ ctrim * D.S ^ X.m → D.comp.u s z1 = z0 →
        w.chart s z0' = p_mark → |axial z0'| ≤ ctrim * D.S ^ X.m → D.comp.u s z1' = z0' →
          (z1' = z1 ∨ z1' = L.kind.deck z1) ∧
          (¬ L.kind.isReflected → axial z1' = D.xi s) ∧
          |axial z1'| = |D.xi s| :=
  D.xi_unique

/-! ## The chart tension of the identity is zero

The following generic computation is the classical coordinate form of the tension field,
`tensionVecGen g g id = 0`: the two Christoffel sums cancel and the second derivative of the
identity chart representative vanishes.  It is independent of the first-variation predicate and
therefore gives a genuine model check on the cylinder. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [I.Boundaryless]

theorem chartTensionGen_id_apply
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M)
    (k : Fin (Module.finrank ℝ E)) :
    chartTensionGen g g id x k = 0 := by
  unfold chartTensionGen
  simp only [id_eq]
  set z : E := extChartAt I x x
  set F : E → E :=
    fun w => extChartAt I x ((extChartAt I x).symm w)
  have hz : z ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source (mem_extChartAt_source x)
  have htarget_open : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  have hFz : F z = z := (extChartAt I x).right_inv hz
  have hderiv (i a : Fin (Module.finrank ℝ E)) (w : E)
      (hw : w ∈ (extChartAt I x).target) :
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (fun u => modelCoord (F u) a) w = if i = a then 1 else 0 := by
    rw [DifferentialGeometry.Tensor.Coordinates.partialDeriv]
    have hcongr : fderiv ℝ (fun u => modelCoord (F u) a) w =
        fderiv ℝ (fun u => modelCoord u a) w := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [htarget_open.mem_nhds hw] with v hv
      change modelCoord (extChartAt I x ((extChartAt I x).symm v)) a =
        modelCoord v a
      rw [(extChartAt I x).right_inv hv]
    rw [hcongr]
    let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
      DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
    have hlin : (fun u : E => modelCoord u a) = fun u => b.coord a u := rfl
    rw [hlin]
    have hf : fderiv ℝ (fun u : E => b.coord a u) w =
        (b.coord a).toContinuousLinearMap := by
      change fderiv ℝ (fun u : E => (b.coord a).toContinuousLinearMap u) w = _
      rw [(ContinuousLinearMap.hasFDerivAt (b.coord a).toContinuousLinearMap).fderiv]
    rw [hf]
    change (b.coord a) (b i) = _
    rw [Module.Basis.coord_apply]
    exact Module.Basis.repr_self_apply _ _ _
  have hsecond (i j k : Fin (Module.finrank ℝ E)) :
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (fun w => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
          (fun u => modelCoord (F u) k) w) z = 0 := by
    have hconst : (fun w => DifferentialGeometry.Tensor.Coordinates.partialDeriv
        (E := E) j (fun u => modelCoord (F u) k) w) =ᶠ[𝓝 z]
          (fun _ => if j = k then 1 else 0) := by
      filter_upwards [htarget_open.mem_nhds hz] with w hw
      rw [hderiv j k w hw]
    rw [DifferentialGeometry.Tensor.Coordinates.partialDeriv]
    have hzero : fderiv ℝ (fun w => DifferentialGeometry.Tensor.Coordinates.partialDeriv
        (E := E) j (fun u => modelCoord (F u) k) w) z = 0 := by
      rw [hconst.fderiv_eq]
      simp
    rw [hzero]
    simp
  have hsum1 (i j k : Fin (Module.finrank ℝ E)) :
      (∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Operator.chartChristoffel g x i j l z *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
              (fun u => modelCoord (F u) k) z)
        = DifferentialGeometry.Geometry.Operator.chartChristoffel g x i j k z := by
    have hkk : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
        (fun u => modelCoord (F u) k) z = 1 := by
      simpa using hderiv k k z hz
    rw [Finset.sum_eq_single k]
    · rw [hkk]
      ring
    · intro b _ hb
      have hbk : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b
          (fun u => modelCoord (F u) k) z = 0 := by
        simpa [hb] using hderiv b k z hz
      rw [hbk]
      ring
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  have hsum2 (i j k : Fin (Module.finrank ℝ E)) :
      (∑ a : Fin (Module.finrank ℝ E),
          ∑ b : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Operator.chartChristoffel g x a b k z *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                (fun u => modelCoord (F u) a) z *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                (fun u => modelCoord (F u) b) z)
        = DifferentialGeometry.Geometry.Operator.chartChristoffel g x i j k z := by
    have hii : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (fun u => modelCoord (F u) i) z = 1 := by
      simpa using hderiv i i z hz
    rw [Finset.sum_eq_single i]
    · rw [hii]
      simp only [mul_one]
      have hjj : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
          (fun u => modelCoord (F u) j) z = 1 := by
        simpa using hderiv j j z hz
      rw [Finset.sum_eq_single j]
      · rw [hjj]
        ring
      · intro b _ hb
        have hjb : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
            (fun u => modelCoord (F u) b) z = 0 := by
          simpa [Ne.symm hb] using hderiv j b z hz
        rw [hjb]
        ring
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    · intro a _ ha
      rw [Finset.sum_eq_zero]
      intro b _
      have hia : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
          (fun u => modelCoord (F u) a) z = 0 := by
        simpa [Ne.symm ha] using hderiv i a z hz
      rw [hia]
      ring
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hterm (i j k : Fin (Module.finrank ℝ E)) :
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
          (fun w => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
            (fun u => modelCoord (F u) k) w) z
        - ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Operator.chartChristoffel g x i j l z *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
                (fun u => modelCoord (F u) k) z
        + ∑ a : Fin (Module.finrank ℝ E),
            ∑ b : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Geometry.Operator.chartChristoffel g x a b k (F z) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                  (fun u => modelCoord (F u) a) z *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                  (fun u => modelCoord (F u) b) z) = 0 := by
    rw [hsecond i j k, hsum1 i j k, hFz, hsum2 i j k]
    ring
  refine Finset.sum_eq_zero ?_
  intro i _
  refine Finset.sum_eq_zero ?_
  intro j _
  rw [hterm i j k, mul_zero]

omit [BoundarylessManifold I M] in
theorem tensionVecGen_id_eq_zero
    (g : SmoothRiemannianMetric I M) (x : M) :
    tensionVecGen g g (id : M → M) x = 0 := by
  unfold tensionVecGen
  apply Finset.sum_eq_zero
  intro k _
  rw [chartTensionGen_id_apply]
  simp only [zero_smul]

/-- The axial Gaussian-weighted identity tension `(0, x/2)`: the gradient of the log-density
`-x²/4` of the Gaussian weight.  This is the correction `-du(∇ log ρ)` that distinguishes the
Gaussian-weighted tension from the unweighted Riemannian tension. -/
def cylinderGaussianWeightedIdentityTension (p : Cylinder) :
    TangentSpace CylinderModel p :=
  (0, axial p / 2)

/-- The Gaussian-weighted identity tension is nonzero at the axial point `(0, 1)`, whereas the
unweighted chart tension of the identity is zero. -/
theorem cylinderGaussianWeightedIdentityTension_ne_zero :
    cylinderGaussianWeightedIdentityTension
      (Classical.choice (inferInstance : Nonempty CylinderSphere), 1) ≠ 0 := by
  intro h
  have h2 :
      (cylinderGaussianWeightedIdentityTension
        (Classical.choice (inferInstance : Nonempty CylinderSphere), 1)).2 = 0 := by
    rw [h]
    rfl
  simp [cylinderGaussianWeightedIdentityTension, axial] at h2

/-! ## The identity tension and the Gaussian weight

The first-variation identity `τ_{g,g}(id) = 0` is the standard statement that the identity is a
critical point of the Dirichlet energy.  The predicate records exactly that criticality; the
lemma below exposes the energy-criticality hypothesis without hiding it.  The one-dimensional
computation after it shows the Gaussian weight adds the nonzero field `x/2`, so the two
conventions genuinely differ on an axial function. -/

/-- The logarithmic density of the Gaussian weight on the axial line. -/
def lineGaussianLogDensity (x : ℝ) : ℝ := -(x ^ 2) / 4

/-- The one-dimensional Gaussian-weighted tension of the identity map is
`-d/dx log ρ(x) = x/2`: the gradient of the log-density is the correction that distinguishes
the Gaussian-weighted tension from the unweighted Riemannian one. -/
def lineGaussianWeightedTension (x : ℝ) : ℝ :=
  -deriv (fun y : ℝ => Real.log (Real.exp (lineGaussianLogDensity y))) x

/-- Computation of the one-dimensional Gaussian-weighted tension. -/
theorem lineGaussianWeightedTension_eq (x : ℝ) :
    lineGaussianWeightedTension x = x / 2 := by
  have hlog : (fun y : ℝ => Real.log (Real.exp (lineGaussianLogDensity y))) =
      lineGaussianLogDensity := by
    funext y
    rw [Real.log_exp]
  unfold lineGaussianWeightedTension
  rw [hlog]
  unfold lineGaussianLogDensity
  have hderiv : deriv (fun y : ℝ => -(y ^ 2) / 4) x = -x / 2 := by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow (n := 2) (x := x)
    have h2 : HasDerivAt (fun y : ℝ => -(y ^ 2) / 4) (-(2 * x) / 4) x := by
      simpa using h1.neg.div_const 4
    rw [h2.deriv]
    ring
  rw [hderiv]
  ring

/-- The Gaussian-weighted tension of the identity is nonzero at the axial point `x = 1`, while
the unweighted tension is zero. -/
theorem lineGaussianWeightedTension_ne_zero : lineGaussianWeightedTension 1 ≠ 0 := by
  rw [lineGaussianWeightedTension_eq]
  norm_num

/-! ## Concrete regressions distinguishing all three cylinder models, reflected double-cover
fundamental class, and chart-response functional uniqueness -/

section CylinderModelAndMarkingRegressions

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.RicciFlow.Surgery.Topology (ThreeSpace ThreeModel)

/-- Concrete chart family for the product cylinder `S²_{√2} × ℝ`: the identity map. -/
def F_prod : ℝ → Cylinder → Cylinder := fun _ p => p

/-- Concrete chart family for the untwisted projective quotient `ℝP² × ℝ`. -/
def F_proj : ℝ → Cylinder → Geometry.CylinderAntipodalQuotient :=
  fun _ p => Geometry.cylinderAntipodalQuotientMap p

/-- Concrete chart family for the reflected quotient `(ω, x) ~ (-ω, -x)`. -/
def F_refl : ℝ → Cylinder → Geometry.CylinderDiagonalQuotient :=
  fun _ p => Geometry.cylinderDiagonalQuotientMap p

theorem F_prod_smooth (s : ℝ) : ContMDiff CylinderModel CylinderModel ∞ (F_prod s) :=
  contMDiff_id

theorem F_prod_immersion (s : ℝ) (p : Cylinder) :
    Function.Injective (mfderiv CylinderModel CylinderModel (F_prod s) p) := by
  change Function.Injective (mfderiv CylinderModel CylinderModel (id : Cylinder → Cylinder) p)
  rw [mfderiv_id]
  intro u v huv
  exact huv

theorem F_prod_isQuotientTubeEmbedding (X : CylinderExponents) (J c : ℝ) :
    IsQuotientTubeEmbedding X F_prod J c .product := by
  intro s _
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro p _ q _
    simp [F_prod, CylinderType.deck]
  · intro U hU _
    have heq : F_prod s '' (U ∩ axialTube c X.m s) = U ∩ axialTube c X.m s := by
      ext p
      simp [F_prod]
    rw [heq]
    exact hU.inter (isOpen_axialTube c X.m s)

theorem F_prod_not_projective (X : CylinderExponents) {J c : ℝ} (hcJ : 0 < c * J ^ X.m) :
    ¬ IsQuotientTubeEmbedding X F_prod J c .projective := by
  intro h
  have heq := isQuotientTubeEmbedding_unique_kind hcJ (F_prod_isQuotientTubeEmbedding X J c) h
  cases heq

theorem F_prod_not_reflected (X : CylinderExponents) {J c : ℝ} (hcJ : 0 < c * J ^ X.m) :
    ¬ IsQuotientTubeEmbedding X F_prod J c .reflected := by
  intro h
  have heq := isQuotientTubeEmbedding_unique_kind hcJ (F_prod_isQuotientTubeEmbedding X J c) h
  cases heq

private theorem localDiffeo_mfderiv_injective {N : Type*} [TopologicalSpace N]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) N] [IsManifold CylinderModel ∞ N]
    {f : Cylinder → N} (hf : IsLocalDiffeomorph CylinderModel CylinderModel ∞ f)
    (p : Cylinder) :
    Function.Injective (mfderiv CylinderModel CylinderModel f p) := by
  let e := hf.mfderivToContinuousLinearEquiv (by decide : (∞ : WithTop ℕ∞) ≠ 0) p
  intro u v huv
  have hcoe := hf.mfderivToContinuousLinearEquiv_coe (by decide : (∞ : WithTop ℕ∞) ≠ 0) p
  have hu : (e : TangentSpace CylinderModel p →L[ℝ] TangentSpace CylinderModel (f p)) u =
      (e : TangentSpace CylinderModel p →L[ℝ] TangentSpace CylinderModel (f p)) v := by
    rw [hcoe]
    exact huv
  exact e.injective hu

theorem F_proj_smooth (s : ℝ) : ContMDiff CylinderModel CylinderModel ∞ (F_proj s) :=
  Geometry.cylinderAntipodalQuotientMap_isLocalDiffeomorph.contMDiff

theorem F_proj_immersion (s : ℝ) (p : Cylinder) :
    Function.Injective (mfderiv CylinderModel CylinderModel (F_proj s) p) :=
  localDiffeo_mfderiv_injective Geometry.cylinderAntipodalQuotientMap_isLocalDiffeomorph p

theorem F_proj_isQuotientTubeEmbedding (X : CylinderExponents) (J c : ℝ) :
    IsQuotientTubeEmbedding X F_proj J c .projective := by
  intro s _
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    change Geometry.cylinderAntipodalQuotientMap (projectiveMap p) =
      Geometry.cylinderAntipodalQuotientMap p
    rw [Geometry.cylinderAntipodalQuotientMap_eq_iff, Geometry.cylinderAntipodalDiffeomorph_apply]
    right
    rfl
  · intro p _ q _
    change Geometry.cylinderAntipodalQuotientMap p = Geometry.cylinderAntipodalQuotientMap q ↔
      p = q ∨ p = projectiveMap q
    rw [Geometry.cylinderAntipodalQuotientMap_eq_iff, Geometry.cylinderAntipodalDiffeomorph_apply]
    rfl
  · intro U hU _
    exact Geometry.cylinderAntipodalQuotientMap_isLocalDiffeomorph.isOpenMap _
      (hU.inter (isOpen_axialTube c X.m s))

theorem F_proj_not_product (X : CylinderExponents) {J c : ℝ} (hcJ : 0 < c * J ^ X.m) :
    ¬ IsQuotientTubeEmbedding X F_proj J c .product := by
  intro h
  have heq := isQuotientTubeEmbedding_unique_kind hcJ (F_proj_isQuotientTubeEmbedding X J c) h
  cases heq

theorem F_proj_not_reflected (X : CylinderExponents) {J c : ℝ} (hcJ : 0 < c * J ^ X.m) :
    ¬ IsQuotientTubeEmbedding X F_proj J c .reflected := by
  intro h
  have heq := isQuotientTubeEmbedding_unique_kind hcJ (F_proj_isQuotientTubeEmbedding X J c) h
  cases heq

theorem F_refl_smooth (s : ℝ) : ContMDiff CylinderModel CylinderModel ∞ (F_refl s) :=
  Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff

theorem F_refl_immersion (s : ℝ) (p : Cylinder) :
    Function.Injective (mfderiv CylinderModel CylinderModel (F_refl s) p) :=
  localDiffeo_mfderiv_injective Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph p

theorem F_refl_isQuotientTubeEmbedding (X : CylinderExponents) (J c : ℝ) :
    IsQuotientTubeEmbedding X F_refl J c .reflected := by
  intro s _
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    change Geometry.cylinderDiagonalQuotientMap (reflectedMap p) =
      Geometry.cylinderDiagonalQuotientMap p
    rw [Geometry.cylinderDiagonalQuotientMap_eq_iff, Geometry.cylinderDiagonalDiffeomorph_apply]
    right
    rfl
  · intro p _ q _
    change Geometry.cylinderDiagonalQuotientMap p = Geometry.cylinderDiagonalQuotientMap q ↔
      p = q ∨ p = reflectedMap q
    rw [Geometry.cylinderDiagonalQuotientMap_eq_iff, Geometry.cylinderDiagonalDiffeomorph_apply]
    rfl
  · intro U hU _
    exact Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph.isOpenMap _
      (hU.inter (isOpen_axialTube c X.m s))

theorem F_refl_not_product (X : CylinderExponents) {J c : ℝ} (hcJ : 0 < c * J ^ X.m) :
    ¬ IsQuotientTubeEmbedding X F_refl J c .product := by
  intro h
  have heq := isQuotientTubeEmbedding_unique_kind hcJ (F_refl_isQuotientTubeEmbedding X J c) h
  cases heq

theorem F_refl_not_projective (X : CylinderExponents) {J c : ℝ} (hcJ : 0 < c * J ^ X.m) :
    ¬ IsQuotientTubeEmbedding X F_refl J c .projective := by
  intro h
  have heq := isQuotientTubeEmbedding_unique_kind hcJ (F_refl_isQuotientTubeEmbedding X J c) h
  cases heq

/-- Combined regression distinguishing all three cylinder types on their concrete smooth
models `(F_prod, F_proj, F_refl)` simultaneously. -/
theorem three_cylinder_models_distinguished
    (X : CylinderExponents) {J c : ℝ} (hcJ : 0 < c * J ^ X.m) :
    (IsQuotientTubeEmbedding X F_prod J c .product ∧
      ¬ IsQuotientTubeEmbedding X F_prod J c .projective ∧
      ¬ IsQuotientTubeEmbedding X F_prod J c .reflected) ∧
    (IsQuotientTubeEmbedding X F_proj J c .projective ∧
      ¬ IsQuotientTubeEmbedding X F_proj J c .product ∧
      ¬ IsQuotientTubeEmbedding X F_proj J c .reflected) ∧
    (IsQuotientTubeEmbedding X F_refl J c .reflected ∧
      ¬ IsQuotientTubeEmbedding X F_refl J c .product ∧
      ¬ IsQuotientTubeEmbedding X F_refl J c .projective) :=
  ⟨⟨F_prod_isQuotientTubeEmbedding X J c,
      F_prod_not_projective X hcJ, F_prod_not_reflected X hcJ⟩,
   ⟨F_proj_isQuotientTubeEmbedding X J c,
      F_proj_not_product X hcJ, F_proj_not_reflected X hcJ⟩,
   ⟨F_refl_isQuotientTubeEmbedding X J c,
      F_refl_not_product X hcJ, F_refl_not_projective X hcJ⟩⟩

/-- Regression confirming `ReflectedPlaneClass` carries a continuous lift to
`OrientationDoubleCover M` whose central-section image realizes `planeClass` as the pushforward
of a nonzero mod-2 class in `H₂(liftedPlane; F₂)`. -/
theorem reflectedPlaneClass_double_cover_regression
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    {X : CylinderExponents} {L : Marking (M := M) X} {F : ℝ → Cylinder → M}
    (P : ReflectedPlaneClass X L F) :
    (∀ p : Cylinder, orientationDoubleCoverProj M (P.liftedChart p) = F (L.J : ℝ) p) ∧
    (∀ p ∈ centralSection, P.liftedChart (CylinderType.reflected.deck p) = P.liftedChart p) ∧
    (∃ cP : ModTwoHomology ↥P.liftedPlane 2,
      cP ≠ 0 ∧ ModTwoHomologyMap P.liftedPlane 2 cP = P.planeClass) ∧
    P.planeClass ≠ 0 :=
  ⟨P.liftedChart_proj, P.liftedChart_deck, P.fundamentalClass, P.nonzero⟩

/-- Regression confirming `IsChartResponseFunctionals` uniquely pins `func.time v` and
`func.shape v` whenever a smooth Lichnerowicz-heat solution exists for `v`, and blocks
rescaling `func.shape` by `cScale ≠ 1`. -/
theorem chartResponseFunctionals_uniqueness_regression
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    {X : CylinderExponents}
    {S : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos)}
    {kind : CylinderType}
    {F : ℝ → Cylinder → M}
    {hF : ∀ s, ContMDiff CylinderModel ThreeModel ∞ (F s)}
    {hinj : ∀ s p, Function.Injective (mfderiv CylinderModel ThreeModel (F s) p)}
    {c : ℝ} {η : ChartCutoffProfile}
    {func₁ func₂ : ChartFunctionals ThreeModel M}
    (h1 : IsChartResponseFunctionals X S kind F hF hinj c η func₁)
    (h2 : IsChartResponseFunctionals X S kind F hF hinj c η func₂)
    {v : SymmTensor02Field ThreeModel M}
    (W : SolvesLichnerowiczHeatOn (M := M) S)
    (hW0 : ∀ x : M, W.h 0 x = v.toTensor0SField x) :
    func₁.time v = func₂.time v ∧ func₁.shape v = func₂.shape v ∧
      (∀ cScale : ℝ, func₁.shape v ≠ 0 →
        IsChartResponseFunctionals X S kind F hF hinj c η
          { time := func₁.time, shape := cScale • func₁.shape,
            reflectedCoeff := func₁.reflectedCoeff } →
        cScale = 1) := by
  let : IsManifold ThreeModel 1 M := IsManifold.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  obtain ⟨ht, hs, _⟩ := isChartResponseFunctionals_unique_of_solvesLichnerowiczHeat
    h1 h2 W hW0
  refine ⟨ht, hs, fun cScale hv hscaled => ?_⟩
  exact isChartResponseFunctionals_scale_shape_eq_one h1 hscaled W hW0 hv

/-- Regression confirming `T.psiNormalized` has exact shape response `+1` (both in
`propTestLimitMatrix` and in integral form), whereas raw `T.psi` has `-T.variance ≠ 1`
whenever `T.variance ≠ 1`. -/
theorem scalarTestPair_psiNormalized_response_regression (T : ScalarTestPair) (P'' : ℝ) :
    (-(propTestLimitMatrix T P'' 1 1) / T.variance = 1 ∧
      (∫ p, T.psiNormalized p ∂cylinderGaussianMeasure = 0) ∧
      (∫ p, T.psiNormalized p * (-(T.profile p) - 2 * P'')
        ∂cylinderGaussianMeasure = 1)) ∧
    propTestLimitMatrix T P'' 1 1 = -T.variance ∧
    (T.variance ≠ 1 → propTestLimitMatrix T P'' 1 1 ≠ 1) := by
  refine ⟨scalarTestPair_psiNormalized_response_eq_one T P'', rfl, fun hne heq => ?_⟩
  have h0 : propTestLimitMatrix T P'' 1 1 = -T.variance := rfl
  have hvar := scalarTestPair_variance_pos T
  linarith

/-- Regression confirming `T.psiNormalized - thetaFromClock T κ * T.rho` annihilates `κ.kappa`
in Gaussian `L²` (`paper/generic-type-i.tex:14420`). -/
theorem thetaFromClock_annihilates_clock (T : ScalarTestPair)
    (κ : ClockPerturbation T) :
    ∫ p, (T.psiNormalized p - thetaFromClock T κ * T.rho p) * κ.kappa p
      ∂cylinderGaussianMeasure = 0 := by
  let : MeasurableSpace CylinderSphere := sphereMeasurableSpace
  let : BorelSpace CylinderSphere := sphereBorelSpace
  have hsupp_psi : Function.support (fun p => T.psiNormalized p * κ.kappa p) ⊆
      cylinderSlab 1 := by
    intro p hp
    have hne : T.psiNormalized p ≠ 0 := fun h0 => hp (by simp [h0])
    have hr : T.rho p ≠ 0 := fun h0 =>
      hne (by simp [ScalarTestPair.psiNormalized, ScalarTestPair.psi, h0])
    simpa only [cylinderSlab, Set.mem_ofPred_eq] using le_of_lt (T.support p hr)
  have hcont_psi : Continuous (fun p => T.psiNormalized p * κ.kappa p) :=
    T.psiNormalized_smooth.continuous.mul κ.kappa_smooth.continuous
  have hint_psi : Integrable (fun p => T.psiNormalized p * κ.kappa p)
      cylinderGaussianMeasure :=
    hcont_psi.integrable_of_hasCompactSupport (μ := cylinderGaussianMeasure)
      (HasCompactSupport.of_support_subset_isCompact (isCompact_cylinderSlab 1) hsupp_psi)
  have hsupp_rho : Function.support (fun p => T.rho p * κ.kappa p) ⊆ cylinderSlab 1 := by
    intro p hp
    have hr : T.rho p ≠ 0 := fun h0 => hp (by simp [h0])
    simpa only [cylinderSlab, Set.mem_ofPred_eq] using le_of_lt (T.support p hr)
  have hcont_rho : Continuous (fun p => T.rho p * κ.kappa p) :=
    T.rho_smooth.continuous.mul κ.kappa_smooth.continuous
  have hint_rho : Integrable (fun p => T.rho p * κ.kappa p) cylinderGaussianMeasure :=
    hcont_rho.integrable_of_hasCompactSupport (μ := cylinderGaussianMeasure)
      (HasCompactSupport.of_support_subset_isCompact (isCompact_cylinderSlab 1) hsupp_rho)
  have hrew : (fun p => (T.psiNormalized p - thetaFromClock T κ * T.rho p) * κ.kappa p) =
      fun p => T.psiNormalized p * κ.kappa p - thetaFromClock T κ * (T.rho p * κ.kappa p) := by
    funext p; ring
  rw [hrew, integral_sub hint_psi (hint_rho.const_mul (thetaFromClock T κ)),
    integral_const_mul]
  unfold thetaFromClock
  rw [div_mul_cancel₀ _ κ.rho_moment_ne_zero, sub_self]

/-- Regression confirming `IsChartResponseFunctionals` uniquely pins `func.reflectedCoeff`
(vanishing identically when `¬ kind.isReflected`, and pinned by the `dx²` projection limit on
reflected axes). -/
theorem isChartResponseFunctionals_pins_reflectedCoeff
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    {X : CylinderExponents}
    {S : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos)}
    {kind : CylinderType}
    {F : ℝ → Cylinder → M}
    {hF : ∀ s, ContMDiff CylinderModel ThreeModel ∞ (F s)}
    {hinj : ∀ s p, Function.Injective (mfderiv CylinderModel ThreeModel (F s) p)}
    {c : ℝ} {η : ChartCutoffProfile}
    {func₁ func₂ : ChartFunctionals ThreeModel M}
    (h1 : IsChartResponseFunctionals X S kind F hF hinj c η func₁)
    (h2 : IsChartResponseFunctionals X S kind F hF hinj c η func₂) :
    (¬ kind.isReflected → func₁.reflectedCoeff = 0) ∧
    (∀ (v : SymmTensor02Field ThreeModel M)
      (W : SolvesLichnerowiczHeatOn (M := M) S),
      (∀ x : M, W.h 0 x = v.toTensor0SField x) →
      func₁.reflectedCoeff v = func₂.reflectedCoeff v) := by
  let : IsManifold ThreeModel 1 M := IsManifold.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  refine ⟨fun hk => h1.2.2.1 hk, fun v W hW0 => ?_⟩
  exact (isChartResponseFunctionals_unique_of_solvesLichnerowiczHeat h1 h2 W hW0).2.2

/-- Item 1 regression: for ANY two marked witnesses `w₁ w₂ : MarkedWitness X L` with the same
marking `L` (`L.signed = some s`) and the same arc parameter `y`, their marked points coincide in
`M` on the common ambient arc `s.ambientArc y`, and both satisfy `GraphLipschitzOnBox` on the
exact same common ambient box `s.ambientBox` in the exact same fixed atlas chart `s.chart`. -/
theorem signed_witnesses_same_ambient_point
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [BoundarylessManifold ThreeModel M]
    {X : CylinderExponents} {L : Marking (M := M) X}
    {s : SignedAxisData M} (hs : L.signed = some s)
    (w₁ w₂ : MarkedWitness X L) {y : ℝ}
    (hy₁ : w₁.mark_arc = some y) (hy₂ : w₂.mark_arc = some y) :
    w₁.mark_point = some (s.ambientArc y) ∧
    w₂.mark_point = some (s.ambientArc y) ∧
    w₁.mark_point = w₂.mark_point ∧
    GraphLipschitzOnBox (w₁.chart (L.J : ℝ)) (tensor0Fun (w₁.graph (L.J : ℝ)))
      (axialTube (L.cstar : ℝ) X.m (L.J : ℝ)) s (L.Creg : ℝ) ∧
    GraphLipschitzOnBox (w₂.chart (L.J : ℝ)) (tensor0Fun (w₂.graph (L.J : ℝ)))
      (axialTube (L.cstar : ℝ) X.m (L.J : ℝ)) s (L.Creg : ℝ) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨_, ⟨p₁, y₁, hp₁, hy₁', hpy₁, _⟩, _⟩ := w₁.signed_mark s hs
  obtain ⟨_, ⟨p₂, y₂, hp₂, hy₂', hpy₂, _⟩, _⟩ := w₂.signed_mark s hs
  have heq₁ : y₁ = y := Option.some.inj (hy₁'.symm.trans hy₁)
  have heq₂ : y₂ = y := Option.some.inj (hy₂'.symm.trans hy₂)
  subst heq₁ heq₂
  rw [hpy₁] at hp₁
  rw [hpy₂] at hp₂
  exact ⟨hp₁, hp₂, hp₁.trans hp₂.symm, w₁.graph_lipschitz s hs, w₂.graph_lipschitz s hs⟩

/-- Item 3 regression: `defaultExponents` works for ANY `ECyl EUnder : ℝ` and `0 < betaCyl`,
including any `E_min > 2` supplied by BK Theorem 1.5. -/
theorem defaultExponents_arbitrary_threshold
    (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl) :
    let X := defaultExponents ECyl betaCyl EUnder hbeta
    1 < X.Eexp ∧ ECyl ≤ X.Eexp ∧ EUnder ≤ X.Eexp ∧
      X.a0 * (X.Eexp - 1 / 2) < 1 - X.D / 2 ∧ X.a0 < (2 * X.Eexp + 2)⁻¹ := by
  dsimp only
  let X := defaultExponents ECyl betaCyl EUnder hbeta
  exact ⟨X.E_gt_one, X.E_ge_cyl, X.E_ge_under, X.a0_signed, X.a0_lt_inv⟩

/-- Explicit instantiation of `defaultExponents` at `EUnder = 10 > 2`. -/
theorem defaultExponents_threshold_ten_test :
    let X := defaultExponents 2 (1 / 9216) 10 (by norm_num)
    (10 : ℝ) ≤ X.Eexp ∧ 1 < X.Eexp ∧
      X.a0 * (X.Eexp - 1 / 2) < 1 - X.D / 2 ∧ X.a0 < (2 * X.Eexp + 2)⁻¹ := by
  have h := defaultExponents_arbitrary_threshold 2 (1 / 9216) 10 (by norm_num)
  exact ⟨h.2.2.1, h.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Base sphere point `(1, 0, 0) ∈ S²` used in concrete quotient-orbit regressions. -/
noncomputable def regBaseSpherePt : CylinderSphere :=
  let v : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
  ⟨v, by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [v, Fin.sum_univ_three]⟩

private lemma regBaseSpherePt_neg_ne : -regBaseSpherePt ≠ regBaseSpherePt := by
  intro hneg
  have hcoord := congrArg (fun u : CylinderSphere => (u : EuclideanSpace ℝ (Fin 3)) 0) hneg
  have hneg0 : (↑(-regBaseSpherePt) : EuclideanSpace ℝ (Fin 3)) 0 =
      -((regBaseSpherePt : EuclideanSpace ℝ (Fin 3)) 0) := rfl
  have h1 : (regBaseSpherePt : EuclideanSpace ℝ (Fin 3)) 0 = 1 := rfl
  linarith

/-- The projective quotient model `F_proj` satisfies the repaired deck-orbit tube injectivity
condition on every closed axial tube `{|x| ≤ R}`. -/
theorem F_proj_tube_deck_inj (s R : ℝ) (p q : Cylinder)
    (_hp : |axial p| ≤ R) (_hq : |axial q| ≤ R)
    (heq : F_proj s p = F_proj s q) :
    p = q ∨ p = CylinderType.projective.deck q := by
  change Geometry.cylinderAntipodalQuotientMap p = Geometry.cylinderAntipodalQuotientMap q at heq
  rw [Geometry.cylinderAntipodalQuotientMap_eq_iff,
    Geometry.cylinderAntipodalDiffeomorph_apply] at heq
  exact heq

/-- The reflected quotient model `F_refl` satisfies the repaired deck-orbit tube injectivity
condition on every closed axial tube `{|x| ≤ R}`. -/
theorem F_refl_tube_deck_inj (s R : ℝ) (p q : Cylinder)
    (_hp : |axial p| ≤ R) (_hq : |axial q| ≤ R)
    (heq : F_refl s p = F_refl s q) :
    p = q ∨ p = CylinderType.reflected.deck q := by
  change Geometry.cylinderDiagonalQuotientMap p = Geometry.cylinderDiagonalQuotientMap q at heq
  rw [Geometry.cylinderDiagonalQuotientMap_eq_iff,
    Geometry.cylinderDiagonalDiffeomorph_apply] at heq
  exact heq

/-- Ordinary injectivity on `{|x| ≤ R}` fails for `F_proj` (and hence the old `StoppedChartData`
excluded `.projective` models). -/
theorem F_proj_not_ordinary_inj (s R : ℝ) (hR : 0 ≤ R) :
    ¬ (∀ p q : Cylinder, |axial p| ≤ R → |axial q| ≤ R →
      F_proj s p = F_proj s q → p = q) := by
  intro hinj
  let p : Cylinder := (regBaseSpherePt, 0)
  let q : Cylinder := (-regBaseSpherePt, 0)
  have hpR : |axial p| ≤ R := by simpa [p, axial] using hR
  have hqR : |axial q| ≤ R := by simpa [q, axial] using hR
  have heq : F_proj s p = F_proj s q := by
    change Geometry.cylinderAntipodalQuotientMap p = Geometry.cylinderAntipodalQuotientMap q
    rw [Geometry.cylinderAntipodalQuotientMap_eq_iff, Geometry.cylinderAntipodalDiffeomorph_apply]
    right
    change (regBaseSpherePt, (0 : ℝ)) = (-(-regBaseSpherePt), (0 : ℝ))
    simp
  have hpq := hinj p q hpR hqR heq
  have hfst : regBaseSpherePt = -regBaseSpherePt := congrArg Prod.fst hpq
  exact regBaseSpherePt_neg_ne hfst.symm

/-- Ordinary injectivity on `{|x| ≤ R}` fails for `F_refl` (and hence the old `StoppedChartData`
excluded `.reflected` models). -/
theorem F_refl_not_ordinary_inj (s R : ℝ) (hR : 0 ≤ R) :
    ¬ (∀ p q : Cylinder, |axial p| ≤ R → |axial q| ≤ R →
      F_refl s p = F_refl s q → p = q) := by
  intro hinj
  let p : Cylinder := (regBaseSpherePt, 0)
  let q : Cylinder := (-regBaseSpherePt, 0)
  have hpR : |axial p| ≤ R := by simpa [p, axial] using hR
  have hqR : |axial q| ≤ R := by simpa [q, axial] using hR
  have heq : F_refl s p = F_refl s q := by
    change Geometry.cylinderDiagonalQuotientMap p = Geometry.cylinderDiagonalQuotientMap q
    rw [Geometry.cylinderDiagonalQuotientMap_eq_iff, Geometry.cylinderDiagonalDiffeomorph_apply]
    right
    change (regBaseSpherePt, (0 : ℝ)) = (-(-regBaseSpherePt), -(0 : ℝ))
    simp
  have hpq := hinj p q hpR hqR heq
  have hfst : regBaseSpherePt = -regBaseSpherePt := congrArg Prod.fst hpq
  exact regBaseSpherePt_neg_ne hfst.symm

/-- The projective model `F_proj` satisfies the repaired deck-orbit `xi_unique` property with
`comp.u = id`. -/
theorem F_proj_xi_unique (s R : ℝ) (z0 : Cylinder) (hz0 : |axial z0| ≤ R) :
    let p_mark := F_proj s z0
    let xi := axial z0
    ∀ z0' z1 z1' : Cylinder,
      F_proj s z0 = p_mark → |axial z0| ≤ R → id z1 = z0 →
      F_proj s z0' = p_mark → |axial z0'| ≤ R → id z1' = z0' →
        (z1' = z1 ∨ z1' = CylinderType.projective.deck z1) ∧
        (¬ CylinderType.projective.isReflected → axial z1' = xi) ∧
        |axial z1'| = |xi| := by
  intro p_mark xi z0' z1 z1' _ _ hz1 heq' hz0' hz1'
  simp only [id_eq] at hz1 hz1'
  subst hz1
  subst hz1'
  have horb := F_proj_tube_deck_inj s R z1' z1 hz0' hz0 heq'
  refine ⟨horb, fun _ => ?_, ?_⟩
  · rcases horb with rfl | hdeck
    · rfl
    · rw [hdeck]
      rfl
  · rcases horb with rfl | hdeck
    · rfl
    · rw [hdeck]
      rfl

/-- The reflected model `F_refl` satisfies the repaired deck-orbit `xi_unique` property with
`comp.u = id`. -/
theorem F_refl_xi_unique (s R : ℝ) (z0 : Cylinder) (hz0 : |axial z0| ≤ R) :
    let p_mark := F_refl s z0
    let xi := axial z0
    ∀ z0' z1 z1' : Cylinder,
      F_refl s z0 = p_mark → |axial z0| ≤ R → id z1 = z0 →
      F_refl s z0' = p_mark → |axial z0'| ≤ R → id z1' = z0' →
        (z1' = z1 ∨ z1' = CylinderType.reflected.deck z1) ∧
        (¬ CylinderType.reflected.isReflected → axial z1' = xi) ∧
        |axial z1'| = |xi| := by
  intro p_mark xi z0' z1 z1' _ _ hz1 heq' hz0' hz1'
  simp only [id_eq] at hz1 hz1'
  subst hz1
  subst hz1'
  have horb := F_refl_tube_deck_inj s R z1' z1 hz0' hz0 heq'
  refine ⟨horb, fun hnot => (hnot trivial).elim, ?_⟩
  rcases horb with rfl | hdeck
  · rfl
  · rw [hdeck]
    exact abs_neg _

/-- Explicit `xi ≠ 0` and `(ω, 0)` vs `(-ω, 0)` deck-orbit regression for both `F_proj` and
`F_refl`: `(ω, 0)` and `(-ω, 0)` are distinct but share the same image, and at `xi = 1 ≠ 0`
both quotient models satisfy `xi_unique` without contradiction (including the deck pair
`(ω, 1)` and `(-ω, -1)` on `.reflected`). -/
theorem quotient_xi_nonzero_and_zero_orbit_regression (s R : ℝ) (hR : 1 ≤ R) :
    let p0 : Cylinder := (regBaseSpherePt, 0)
    let q0 : Cylinder := (-regBaseSpherePt, 0)
    let p1 : Cylinder := (regBaseSpherePt, 1)
    let q1 : Cylinder := (-regBaseSpherePt, -1)
    (p0 ≠ q0 ∧ F_proj s p0 = F_proj s q0 ∧ p0 = CylinderType.projective.deck q0 ∧
      F_refl s p0 = F_refl s q0 ∧ p0 = CylinderType.reflected.deck q0) ∧
    (axial p1 ≠ 0 ∧
      (∀ z' : Cylinder, |axial z'| ≤ R → F_proj s z' = F_proj s p1 →
        (z' = p1 ∨ z' = CylinderType.projective.deck p1) ∧
        axial z' = axial p1 ∧ |axial z'| = |axial p1|) ∧
      (F_refl s q1 = F_refl s p1 ∧ |axial q1| ≤ R ∧
        (q1 = p1 ∨ q1 = CylinderType.reflected.deck p1) ∧
        |axial q1| = |axial p1|)) := by
  intro p0 q0 p1 q1
  have hp0q0 : p0 ≠ q0 := by
    intro h
    have hfst : regBaseSpherePt = -regBaseSpherePt := congrArg Prod.fst h
    exact regBaseSpherePt_neg_ne hfst.symm
  have hpR : |axial p1| ≤ R := by simpa [p1, axial] using hR
  have hqR : |axial q1| ≤ R := by simpa [q1, axial] using hR
  refine ⟨⟨hp0q0, ?_, ?_, ?_, ?_⟩, ⟨by simp [p1, axial], ?_, ?_, hqR, ?_, ?_⟩⟩
  · change Geometry.cylinderAntipodalQuotientMap p0 = Geometry.cylinderAntipodalQuotientMap q0
    rw [Geometry.cylinderAntipodalQuotientMap_eq_iff, Geometry.cylinderAntipodalDiffeomorph_apply]
    right
    change (regBaseSpherePt, (0 : ℝ)) = (-(-regBaseSpherePt), (0 : ℝ))
    simp
  · simp [p0, q0, CylinderType.deck, projectiveMap]
  · change Geometry.cylinderDiagonalQuotientMap p0 = Geometry.cylinderDiagonalQuotientMap q0
    rw [Geometry.cylinderDiagonalQuotientMap_eq_iff, Geometry.cylinderDiagonalDiffeomorph_apply]
    right
    change (regBaseSpherePt, (0 : ℝ)) = (-(-regBaseSpherePt), -(0 : ℝ))
    simp
  · simp [p0, q0, CylinderType.deck, reflectedMap]
  · intro z' hz' heq
    have hu := F_proj_xi_unique s R p1 hpR z' p1 z' rfl hpR rfl heq hz' rfl
    exact ⟨hu.1, hu.2.1 (by simp [CylinderType.isReflected]), hu.2.2⟩
  · change Geometry.cylinderDiagonalQuotientMap q1 = Geometry.cylinderDiagonalQuotientMap p1
    rw [Geometry.cylinderDiagonalQuotientMap_eq_iff, Geometry.cylinderDiagonalDiffeomorph_apply]
    right
    change (-regBaseSpherePt, (-1 : ℝ)) = (-regBaseSpherePt, -(1 : ℝ))
    simp
  · right; simp [p1, q1, CylinderType.deck, reflectedMap]
  · simp [p1, q1, axial]

/-- `cylinderSphereTensor` (`g_S`) has finite global `L²(dμ̄)` energy and norm `√2`. -/
theorem isL2Tensor_cylinderSphereTensor : IsL2Tensor cylinderSphereTensor := by
  have : IsFiniteMeasure cylinderGaussianMeasure :=
    ⟨by rw [cylinderGaussianMeasure_univ]; exact ENNReal.one_lt_top⟩
  unfold IsL2Tensor
  have hfun : (fun x : Cylinder =>
      normSq0S (I := CylinderModel) cylinderMetric x 2 (cylinderSphereTensor x)) =
      fun _ => (2 : ℝ) := by
    funext x
    exact normSq0S_cylinderSphereTensor x
  rw [hfun]
  exact integrable_const (2 : ℝ)

/-- The global `L²(dμ̄)` norm of `cylinderSphereTensor` is `√2`. -/
theorem l2NormTensor_cylinderSphereTensor :
    l2NormTensor cylinderSphereTensor = Real.sqrt 2 := by
  unfold l2NormTensor l2NormTensorOn
  have hfun : (fun x : Cylinder =>
      normSq0S (I := CylinderModel) cylinderMetric x 2 (cylinderSphereTensor x)) =
      fun _ => (2 : ℝ) := by
    funext x
    exact normSq0S_cylinderSphereTensor x
  simp only [Measure.restrict_univ, hfun, integral_const, cylinderGaussianMeasure_real_univ,
    smul_eq_mul, one_mul]

/-- Concrete finite-energy `Xhom` regression: `Xhom s = (s - S) • cylinderSphereTensor`
vanishes at `S`, satisfies `IsL2Tensor (Xhom s)` for all `s`, and for `s ≠ S` is nonzero with
strictly positive `l2NormTensor`. -/
theorem xhom_nonzero_pos_l2Norm_regression (S : ℝ) :
    let Xhom : ℝ → CylinderTensor 2 := fun s => (s - S) • cylinderSphereTensor
    Xhom S = 0 ∧
    (∀ s : ℝ, IsL2Tensor (Xhom s)) ∧
    (∀ s : ℝ, l2NormTensor (Xhom s) = |s - S| * Real.sqrt 2) ∧
    (∀ s : ℝ, s ≠ S → Xhom s ≠ 0 ∧ 0 < l2NormTensor (Xhom s)) := by
  intro Xhom
  refine ⟨by simp [Xhom], ?_, ?_, ?_⟩
  · intro s
    unfold IsL2Tensor
    have hfun : (fun x : Cylinder =>
        normSq0S (I := CylinderModel) cylinderMetric x 2 (Xhom s x)) =
        fun _ => (s - S) ^ 2 * 2 := by
      funext x
      change normSq0S (I := CylinderModel) cylinderMetric x 2
        ((s - S) • cylinderSphereTensor x) = _
      rw [normSq0S_smul, normSq0S_cylinderSphereTensor]
    have : IsFiniteMeasure cylinderGaussianMeasure :=
      ⟨by rw [cylinderGaussianMeasure_univ]; exact ENNReal.one_lt_top⟩
    rw [hfun]
    exact integrable_const _
  · intro s
    dsimp [Xhom]
    rw [l2NormTensor_smul, l2NormTensor_cylinderSphereTensor]
  · intro s hs
    have hpos : 0 < |s - S| * Real.sqrt 2 := mul_pos (abs_pos.mpr (sub_ne_zero.mpr hs))
      (Real.sqrt_pos.mpr (by norm_num))
    have hnorm : l2NormTensor (Xhom s) = |s - S| * Real.sqrt 2 := by
      dsimp [Xhom]
      rw [l2NormTensor_smul, l2NormTensor_cylinderSphereTensor]
    refine ⟨?_, hnorm ▸ hpos⟩
    intro hzero
    rw [hzero, l2NormTensor_zero] at hnorm
    linarith

/-- Contrast regression: the smooth nonintegrable tensor `growingSphereTensor` (`exp(x²) g_S`)
is nonzero everywhere and fails `IsL2Tensor`, so `l2NormTensor growingSphereTensor` collapses
to `0` by Bochner `integral_undef`. Requiring `IsL2Tensor` rules out this vacuity. -/
theorem growingSphereTensor_not_isL2_and_zero_bochner :
    ¬ IsL2Tensor growingSphereTensor ∧
    (∀ p : Cylinder, growingSphereTensor p ≠ 0) ∧
    l2NormTensor growingSphereTensor = 0 := by
  refine ⟨not_isL2Tensor_growingSphereTensor, ?_, ?_⟩
  · intro p h0
    have hns := normSq0S_cylinderSphereTensor p
    have h1 : normSq0S (I := CylinderModel) cylinderMetric p 2 (growingSphereTensor p) =
        2 * Real.exp (2 * axial p ^ 2) := by
      change normSq0S (I := CylinderModel) cylinderMetric p 2
        (Real.exp (axial p ^ 2) • cylinderSphereTensor p) = _
      rw [normSq0S_smul, hns, ← Real.exp_nat_mul]
      ring_nf
    rw [h0, (normSq0S_eq_zero_iff (I := CylinderModel) cylinderMetric p 2 _).2 rfl] at h1
    have hpos : (0 : ℝ) < 2 * Real.exp (2 * axial p ^ 2) := by positivity
    linarith
  · unfold l2NormTensor l2NormTensorOn
    rw [Measure.restrict_univ,
      MeasureTheory.integral_undef not_isL2Tensor_growingSphereTensor, Real.sqrt_zero]

/-! ## `s38` regressions: horizon-parameterized orders & rotating constant-length fields -/

/-- **`s38` Item 1 regression:** for every admissible harmonic-map order `kHarmonic ≥ 4` and every
horizon-dependent precision function `kOrder K_signed K_ref ≥ kHarmonic + 4` chosen after the
comparison horizons `K_signed = D / a₀ > 1` and `K_ref = D_ref / a₀ > 1` are known
(`paper/generic-type-i.tex:15624`), `defaultExponentsWith` satisfies BOTH strict inequalities
`X.kHarmonic + 3 < X.k` and `X.kHarmonic + 2 < X.k - 1` required by `lem:signed-long-harmonic`
(`Statements/Section15.lean:1257`), and every `MarkedWitness X L` carries metric and velocity
estimates through orders `X.k` and `X.k - 1`.  Includes an explicit horizon-dependent test. -/
theorem defaultExponentsWith_orders_strict_regression
    (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl)
    (kHarmonic : ℕ) (hkH : 4 ≤ kHarmonic)
    (kOrder : ℝ → ℝ → ℕ)
    (hkOrder : ∀ K_signed K_ref : ℝ, 1 < K_signed → 1 < K_ref →
      kHarmonic + 4 ≤ kOrder K_signed K_ref) :
    let X := defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder
    let X_horiz := defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH
      (fun Ks Kr => Nat.ceil Ks + Nat.ceil Kr + kHarmonic + 4)
      (fun _ _ _ _ => by omega)
    1 < X.signedHorizon ∧ 1 < X.reflectedHorizon ∧
      X.kHarmonic + 3 < X.k ∧ X.kHarmonic + 2 < X.k - 1 ∧
      X_horiz.kHarmonic + 3 < X_horiz.k ∧ X_horiz.kHarmonic + 2 < X_horiz.k - 1 := by
  dsimp only
  let X := defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder
  let X_horiz := defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH
    (fun Ks Kr => Nat.ceil Ks + Nat.ceil Kr + kHarmonic + 4)
    (fun _ _ _ _ => by omega)
  exact ⟨X.one_lt_signedHorizon, X.one_lt_reflectedHorizon,
    X.harmonic_metric_order_lt_k, X.harmonic_velocity_order_lt_k_sub_one,
    X_horiz.harmonic_metric_order_lt_k, X_horiz.harmonic_velocity_order_lt_k_sub_one⟩

/-- North pole `(0, 0, 1) ∈ S²` used for the constant-length rotating-field Hölder regression. -/
noncomputable def regNorthPole : CylinderSphere :=
  let v : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1]
  ⟨v, by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [v, Fin.sum_univ_three]⟩

/-- At the north pole `p₀ = (0, 0, 1)`, the third ambient gradient `earlySeedFrame 2 (p₀, t)`
vanishes identically because `e₂ = p₀` is normal to `T_{p₀} S²`. -/
private lemma earlySeedFrame_two_northPole (t : ℝ) :
    earlySeedFrame 2 (regNorthPole, t) = 0 := by
  have hinner : ∀ w : TangentSpace CylinderModel (regNorthPole, t),
      cylinderModelMetric.inner (regNorthPole, t) (earlySeedFrame 2 (regNorthPole, t)) w = 0 := by
    intro w
    have h1 := earlySeedFrame_inner_lt_three 2 (by decide) (regNorthPole, t) w
    rw [h1]
    have hcoord :
        (DifferentialGeometry.Geometry.dIncl (n := 2) regNorthPole w.1) ⟨2, by decide⟩ =
          ⟪(regNorthPole : EuclideanSpace ℝ (Fin 3)),
            DifferentialGeometry.Geometry.dIncl (n := 2) regNorthPole w.1⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [regNorthPole]
    have horth := DifferentialGeometry.Geometry.dIncl_orth
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2) regNorthPole w.1
    exact mul_eq_zero_of_right (Real.sqrt 2) (hcoord.trans horth)
  by_contra hne
  have hpos := cylinderModelMetric.pos (regNorthPole, t) _ hne
  linarith [hinner (earlySeedFrame 2 (regNorthPole, t))]

/-- At any `(p₀, t)` above the north pole, the three surviving frame vectors
`earlySeedFrame 0`, `earlySeedFrame 1`, `earlySeedFrame 3` form an orthonormal basis of
`T_{(p₀, t)} Cylinder`. -/
private lemma earlySeedFrame_northPole_orthonormal (t : ℝ) :
    let e : Fin 3 → TangentSpace CylinderModel (regNorthPole, t) :=
      ![earlySeedFrame 0 (regNorthPole, t),
        earlySeedFrame 1 (regNorthPole, t),
        earlySeedFrame 3 (regNorthPole, t)]
    ∀ i j : Fin 3,
      cylinderModelMetric.inner (regNorthPole, t) (e i) (e j) = if i = j then 1 else 0 := by
  intro e
  have hspan_repr : ∀ v : TangentSpace CylinderModel (regNorthPole, t),
      ∑ i : Fin 3,
        cylinderModelMetric.inner (regNorthPole, t) (e i) v • e i = v := by
    intro v
    have hinner : ∀ w : TangentSpace CylinderModel (regNorthPole, t),
        cylinderModelMetric.inner (regNorthPole, t)
          ((∑ i : Fin 3, cylinderModelMetric.inner (regNorthPole, t) (e i) v • e i) - v) w = 0 := by
      intro w
      rw [map_sub, sub_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
      simp only [map_smul, smul_apply, smul_eq_mul]
      have hpar := earlySeedFrame_parseval (regNorthPole, t) v w
      rw [Fin.sum_univ_four, earlySeedFrame_two_northPole t, map_zero,
        zero_apply, zero_mul, add_zero] at hpar
      rw [Fin.sum_univ_three]
      dsimp only [e]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      linarith
    by_contra hne
    have hpos := cylinderModelMetric.pos (regNorthPole, t) _ (sub_ne_zero.mpr hne)
    linarith [hinner ((∑ i : Fin 3, cylinderModelMetric.inner (regNorthPole, t) (e i) v • e i) - v)]
  have hspan : Submodule.span ℝ (Set.range e) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [← hspan_repr v]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcard : Fintype.card (Fin 3) =
      Module.finrank ℝ (TangentSpace CylinderModel (regNorthPole, t)) := by
    rw [Fintype.card_fin]
    change 3 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  have hlin : LinearIndependent ℝ e := linearIndependent_of_top_le_span_of_card_eq_finrank
    (by rw [hspan]) hcard
  intro i j
  have hrepr_j := hspan_repr (e j)
  have hself : ∑ k : Fin 3, (if k = j then (1 : ℝ) else 0) • e k = e j := by
    simp
  have heq := Fintype.linearIndependent_iff.mp hlin
    (fun k => cylinderModelMetric.inner (regNorthPole, t) (e k) (e j) -
      if k = j then 1 else 0)
    (by
      simp only [sub_smul, Finset.sum_sub_distrib, hrepr_j, hself, sub_self])
    i
  exact sub_eq_zero.mp heq

/-- Along the vertical fiber `{regNorthPole} × ℝ`, the model tangent vectors `earlySeedFrame i`
are independent of the axial coordinate `t`. -/
private lemma earlySeedFrame_northPole_indep_t (t₁ t₂ : ℝ) (i : Fin 4) :
    earlySeedFrame i (regNorthPole, t₂) = earlySeedFrame i (regNorthPole, t₁) := by
  let v₂ : TangentSpace CylinderModel (regNorthPole, t₁) := earlySeedFrame i (regNorthPole, t₂)
  have h2 : ∀ w : TangentSpace CylinderModel (regNorthPole, t₁),
      cylinderModelMetric.inner (regNorthPole, t₁)
        (v₂ - earlySeedFrame i (regNorthPole, t₁)) w = 0 := by
    intro w
    let w₂ : TangentSpace CylinderModel (regNorthPole, t₂) := w
    rw [map_sub, sub_apply]
    have hinner_eq :
        cylinderModelMetric.inner (regNorthPole, t₁) v₂ w =
        cylinderModelMetric.inner (regNorthPole, t₂)
          (earlySeedFrame i (regNorthPole, t₂)) w₂ := by
      rw [cylinderModelMetric_inner_eq, cylinderModelMetric_inner_eq]
    rw [hinner_eq]
    match i with
    | 0 =>
      rw [earlySeedFrame_inner_lt_three 0 (by decide) (regNorthPole, t₂) w₂,
        earlySeedFrame_inner_lt_three 0 (by decide) (regNorthPole, t₁) w]
      exact sub_self _
    | 1 =>
      rw [earlySeedFrame_inner_lt_three 1 (by decide) (regNorthPole, t₂) w₂,
        earlySeedFrame_inner_lt_three 1 (by decide) (regNorthPole, t₁) w]
      exact sub_self _
    | 2 =>
      rw [earlySeedFrame_two_northPole t₂, earlySeedFrame_two_northPole t₁,
        map_zero, map_zero, zero_apply, zero_apply, sub_self]
    | 3 =>
      rw [earlySeedFrame_inner_three (regNorthPole, t₂) w₂,
        earlySeedFrame_inner_three (regNorthPole, t₁) w]
      exact sub_self _
  by_contra hne
  have hpos := cylinderModelMetric.pos (regNorthPole, t₁) _ (sub_ne_zero.mpr hne)
  linarith [h2 (v₂ - earlySeedFrame i (regNorthPole, t₁))]

/-- Along the vertical fiber `{regNorthPole} × ℝ`, the Riemannian distance of `cylinderMetric`
equals `|t₁ - t₂|`. -/
private lemma cylinderMetric_edist_northPole (t₁ t₂ : ℝ) :
    riemannianEDistOf cylinderMetric (regNorthPole, t₁) (regNorthPole, t₂) =
      ENNReal.ofReal |t₁ - t₂| := by
  rw [← cylinderModelMetric_eq_cylinderMetric_sec15, cylinderModelMetric,
    DifferentialGeometry.Geometry.roundThreeCylinderShrinkerMetric,
    DifferentialGeometry.riemannianEDistOf_prod_right]
  have heuc :
      riemannianEDistOf (I := 𝓘(ℝ, ℝ)) (euclideanMetric (E := ℝ)) t₁ t₂ = edist t₁ t₂ :=
    (IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)) t₁ t₂).symm
  rw [heuc, edist_dist, Real.dist_eq]

/-- Smooth global one-form `η₁ = (earlySeedFrame 0)^♭` on `Cylinder`. -/
noncomputable def regEta1Form : CylinderTensor 1 :=
  Tensor0SBundle.partialEval0SField (I := CylinderModel)
    (metricTensorField (I := CylinderModel) cylinderModelMetric) (earlySeedFrame 0)

/-- Smooth global axial one-form `dx = (earlySeedFrame 3)^♭` on `Cylinder`. -/
noncomputable def regDxForm : CylinderTensor 1 :=
  Tensor0SBundle.partialEval0SField (I := CylinderModel)
    (metricTensorField (I := CylinderModel) cylinderModelMetric) (earlySeedFrame 3)

private lemma regEta1Form_apply (y : Cylinder) (v : TangentSpace CylinderModel y) :
    regEta1Form y ![v] = cylinderModelMetric.inner y (earlySeedFrame 0 y) v := by
  unfold regEta1Form
  rw [Tensor0SBundle.partialEval0SField_apply, Tensor0SBundle.tensor0S_curry_apply_cons]
  have hvec : Fin.cons (earlySeedFrame 0 y) (![v] : Fin 1 → TangentSpace CylinderModel y) =
      vec2 (earlySeedFrame 0 y) v := by
    funext i; fin_cases i <;> rfl
  rw [hvec, metricTensorField_apply]
  rfl

private lemma regDxForm_apply (y : Cylinder) (v : TangentSpace CylinderModel y) :
    regDxForm y ![v] = v.2 := by
  unfold regDxForm
  rw [Tensor0SBundle.partialEval0SField_apply, Tensor0SBundle.tensor0S_curry_apply_cons]
  have hvec : Fin.cons (earlySeedFrame 3 y) (![v] : Fin 1 → TangentSpace CylinderModel y) =
      vec2 (earlySeedFrame 3 y) v := by
    funext i; fin_cases i <;> rfl
  rw [hvec, metricTensorField_apply]
  exact earlySeedFrame_inner_three y v

/-- Smooth constant-length rotating one-form `ω(p, x) = cos x • η₁ + sin x • dx` on `Cylinder`. -/
noncomputable def regRotatingOneForm : CylinderTensor 1 :=
  tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞))
      (fun z : Cylinder => Real.cos z.2)
      (Real.contDiff_cos.contMDiff.comp (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞)))
      regEta1Form +
    tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞))
      (fun z : Cylinder => Real.sin z.2)
      (Real.contDiff_sin.contMDiff.comp (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞)))
      regDxForm

/-- Smooth constant-length rotating symmetric `(0,2)`-tensor
`A(p, x) = (1/4) (cos x • (η₁ ⊗ η₁ - dx ⊗ dx) + sin x • (η₁ ⊗ dx + dx ⊗ η₁))` on `Cylinder`. -/
noncomputable def regRotatingTwoTensor : CylinderTensor 2 :=
  (1 / 4 : ℝ) •
    (tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞))
        (fun z : Cylinder => Real.cos z.2)
        (Real.contDiff_cos.contMDiff.comp (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞)))
        (tensor0SFieldProduct (n := (∞ : WithTop ℕ∞)) regEta1Form regEta1Form -
          tensor0SFieldProduct (n := (∞ : WithTop ℕ∞)) regDxForm regDxForm) +
      tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞))
        (fun z : Cylinder => Real.sin z.2)
        (Real.contDiff_sin.contMDiff.comp (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞)))
        (tensor0SFieldProduct (n := (∞ : WithTop ℕ∞)) regEta1Form regDxForm +
          tensor0SFieldProduct (n := (∞ : WithTop ℕ∞)) regDxForm regEta1Form))

private lemma regRotatingTwoTensor_apply (y : Cylinder)
    (u v : TangentSpace CylinderModel y) :
    regRotatingTwoTensor y ![u, v] =
      (1 / 4 : ℝ) *
        (Real.cos y.2 *
            (regEta1Form y ![u] * regEta1Form y ![v] - regDxForm y ![u] * regDxForm y ![v]) +
          Real.sin y.2 *
            (regEta1Form y ![u] * regDxForm y ![v] + regDxForm y ![u] * regEta1Form y ![v])) := by
  unfold regRotatingTwoTensor
  have h0 : ((![u, v] : Fin 2 → TangentSpace CylinderModel y) ∘ Fin.castAdd 1) = ![u] := by
    funext i; fin_cases i; rfl
  have h1 : ((![u, v] : Fin 2 → TangentSpace CylinderModel y) ∘ Fin.natAdd 1) = ![v] := by
    funext i; fin_cases i; rfl
  simp only [ContMDiffSection.coe_smul, ContMDiffSection.coe_add, ContMDiffSection.coe_sub,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, tensor0SField_smulByFun_apply,
    tensor0SFieldProduct_apply, add_apply, Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply,
    Tensor0SSpace.product_apply, smul_eq_mul, h0, h1]

/-- Pointwise evaluation of `regEta1Form` on `earlySeedFrame i` at `(regNorthPole, t)`. -/
private lemma regEta1Form_eval_northPole (t : ℝ) (i : Fin 4) :
    regEta1Form (regNorthPole, t) (fun _ => earlySeedFrame i (regNorthPole, t)) =
      if i = 0 then 1 else 0 := by
  have hon := earlySeedFrame_northPole_orthonormal t
  have hfun : (fun _ : Fin 1 => earlySeedFrame i (regNorthPole, t)) =
      ![earlySeedFrame i (regNorthPole, t)] := by funext r; fin_cases r; rfl
  rw [hfun, regEta1Form_apply]
  match i with
  | 0 => simpa using hon 0 0
  | 1 => simpa using hon 0 1
  | 2 => rw [earlySeedFrame_two_northPole t, map_zero]; simp
  | 3 => simpa using hon 0 2

/-- Pointwise evaluation of `regDxForm` on `earlySeedFrame i` at `(regNorthPole, t)`. -/
private lemma regDxForm_eval_northPole (t : ℝ) (i : Fin 4) :
    regDxForm (regNorthPole, t) (fun _ => earlySeedFrame i (regNorthPole, t)) =
      if i = 3 then 1 else 0 := by
  have hfun : (fun _ : Fin 1 => earlySeedFrame i (regNorthPole, t)) =
      ![earlySeedFrame i (regNorthPole, t)] := by funext r; fin_cases r; rfl
  rw [hfun, regDxForm_apply]
  exact earlySeedFrame_snd i (regNorthPole, t)

/-- Pointwise evaluation of `regRotatingOneForm` on `earlySeedFrame i` at `(regNorthPole, t)`. -/
private lemma regRotatingOneForm_eval_northPole (t : ℝ) (i : Fin 4) :
    regRotatingOneForm (regNorthPole, t) (fun _ => earlySeedFrame i (regNorthPole, t)) =
      Real.cos t * (if i = 0 then 1 else 0) + Real.sin t * (if i = 3 then 1 else 0) := by
  unfold regRotatingOneForm
  simp only [ContMDiffSection.coe_add, Pi.add_apply, tensor0SField_smulByFun_apply, add_apply,
    Tensor0SSpace.smul_apply, smul_eq_mul, regEta1Form_eval_northPole t i,
    regDxForm_eval_northPole t i]

/-- Smooth symmetric `(0,2)`-tensor field `ḡ + regRotatingTwoTensor` on `Cylinder`. -/
noncomputable def regRotatingSymmField : SymmTensor02Field CylinderModel Cylinder where
  toTensor0SField := metricTensorField (I := CylinderModel) cylinderMetric + regRotatingTwoTensor
  symm' y u v := by
    rw [ContMDiffSection.coe_add, Pi.add_apply, add_apply, add_apply, metricTensorField_apply,
      metricTensorField_apply, regRotatingTwoTensor_apply, regRotatingTwoTensor_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [cylinderMetric.symm]
    ring

lemma regRotatingSymmField_isPosDef : IsPosDefTensor02 regRotatingSymmField := by
  intro y v hv
  have hgn : 0 < cylinderMetric.inner y v v := cylinderMetric.pos y v hv
  have hpar := earlySeedFrame_parseval y v v
  rw [cylinderModelMetric_eq_cylinderMetric_sec15] at hpar
  have hbound_eta_ax :
      (regEta1Form y ![v]) ^ 2 + (regDxForm y ![v]) ^ 2 ≤ cylinderMetric.inner y v v := by
    rw [regEta1Form_apply, regDxForm_apply, ← earlySeedFrame_inner_three y v,
      cylinderModelMetric_eq_cylinderMetric_sec15]
    rw [← hpar, Fin.sum_univ_four]
    have h1nn : 0 ≤ cylinderMetric.inner y (earlySeedFrame 1 y) v *
        cylinderMetric.inner y (earlySeedFrame 1 y) v := mul_self_nonneg _
    have h2nn : 0 ≤ cylinderMetric.inner y (earlySeedFrame 2 y) v *
        cylinderMetric.inner y (earlySeedFrame 2 y) v := mul_self_nonneg _
    nlinarith
  have hA_eq : regRotatingTwoTensor y ![v, v] =
      (1 / 4 : ℝ) *
        (Real.cos y.2 * ((regEta1Form y ![v]) ^ 2 - (regDxForm y ![v]) ^ 2) +
          Real.sin y.2 * (2 * (regEta1Form y ![v] * regDxForm y ![v]))) := by
    rw [regRotatingTwoTensor_apply]; ring
  have hcs :
      |Real.cos y.2 * ((regEta1Form y ![v]) ^ 2 - (regDxForm y ![v]) ^ 2) +
        Real.sin y.2 * (2 * (regEta1Form y ![v] * regDxForm y ![v]))| ≤
      (regEta1Form y ![v]) ^ 2 + (regDxForm y ![v]) ^ 2 := by
    set a := regEta1Form y ![v]
    set b := regDxForm y ![v]
    have hsq :
        (Real.cos y.2 * (a ^ 2 - b ^ 2) + Real.sin y.2 * (2 * (a * b))) ^ 2 +
          (Real.sin y.2 * (a ^ 2 - b ^ 2) - Real.cos y.2 * (2 * (a * b))) ^ 2 =
        (a ^ 2 + b ^ 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq y.2
      nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (2 * (a * b))]
    have hle_sq :
        (Real.cos y.2 * (a ^ 2 - b ^ 2) + Real.sin y.2 * (2 * (a * b))) ^ 2 ≤
          (a ^ 2 + b ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (Real.sin y.2 * (a ^ 2 - b ^ 2) - Real.cos y.2 * (2 * (a * b)))]
    have habs := Real.sqrt_le_sqrt hle_sq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at habs
    exact habs
  have hAbs_le : |regRotatingTwoTensor y ![v, v]| ≤ (1 / 4 : ℝ) * cylinderMetric.inner y v v := by
    rw [hA_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_mul_of_nonneg_left (hcs.trans hbound_eta_ax) (by norm_num)
  have hlow := (abs_le.mp hAbs_le).1
  have hvec : vec2 v v = ![v, v] := by funext i; fin_cases i <;> rfl
  change (metricTensorField (I := CylinderModel) cylinderMetric + regRotatingTwoTensor) y
      (vec2 v v) > 0
  rw [ContMDiffSection.coe_add, Pi.add_apply, add_apply, metricTensorField_apply, hvec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- Smooth global Riemannian metric `Q = ḡ + regRotatingTwoTensor` on `Cylinder`. -/
noncomputable def regRotatingMetric : SmoothRiemannianMetric CylinderModel Cylinder :=
  regRotatingSymmField.toSmoothRiemannianMetric regRotatingSymmField_isPosDef

/-- **`s38` Item 4 regression (constant-length rotating one-form AND rotating metric):**
On the vertical segment `K = {(regNorthPole, t) | t ∈ [0, 1]}`,
1. `regRotatingOneForm` has **exact constant length `1`** at every point of `K` (so the old
   scalar-norm difference `|tensorCNormAt 1 0 ω x - tensorCNormAt 1 0 ω y|` vanishes identically
   on `K`), while our parallel-transport Hölder seminorm `tensorHolderSeminormOn K 1 0 α ω` is
   strictly positive (`≥ √(2 - 2 cos 1) > 0`) for every `0 < α < 1`;
2. `regRotatingMetric - cylinderMetric` has **exact constant length `√2 / 4`** at every point of
   `K` (so the old scalar-norm difference at `Section15.lean:285` vanishes identically on `K`),
   while our parallel-transport Hölder seminorm
   `metricHolderSeminormWith cylinderMetric K 0 α regRotatingMetric` is strictly positive
   (`≥ √(2 - 2 cos 1) / (2√2) > 0`) for every `0 < α < 1`. -/
theorem rotating_constant_length_oneForm_and_metric_holder_regression
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    let K : Set Cylinder := {z : Cylinder | z.1 = regNorthPole ∧ z.2 ∈ Set.Icc (0 : ℝ) 1}
    (∀ z ∈ K, tensorCNormAt 1 0 regRotatingOneForm z = 1) ∧
    (∀ x ∈ K, ∀ y ∈ K,
      |tensorCNormAt 1 0 regRotatingOneForm x - tensorCNormAt 1 0 regRotatingOneForm y| = 0) ∧
    0 < tensorHolderSeminormOn K 1 0 α regRotatingOneForm ∧
    (∀ z ∈ K,
      CheegerGromovCompactness.metricDerivNorm (I := CylinderModel) 0
        regRotatingMetric cylinderMetric cylinderMetric z = Real.sqrt 2 / 4) ∧
    (∀ x ∈ K, ∀ y ∈ K,
      |CheegerGromovCompactness.metricDerivNorm (I := CylinderModel) 0
          regRotatingMetric cylinderMetric cylinderMetric x -
        CheegerGromovCompactness.metricDerivNorm (I := CylinderModel) 0
          regRotatingMetric cylinderMetric cylinderMetric y| = 0) ∧
    0 < metricHolderSeminormWith cylinderMetric K 0 α regRotatingMetric := by
  dsimp only
  set K : Set Cylinder := {z : Cylinder | z.1 = regNorthPole ∧ z.2 ∈ Set.Icc (0 : ℝ) 1}
  have hcos1_lt : Real.cos 1 < 1 := by
    have h := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
      ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩ zero_lt_one
    simpa [Real.cos_zero] using h
  have h1mcos_pos : 0 < 2 - 2 * Real.cos 1 := by linarith
  -- Part 1: one-form constant length on `K`
  have h1_const : ∀ z ∈ K, tensorCNormAt 1 0 regRotatingOneForm z = 1 := by
    rintro ⟨p, t⟩ ⟨hp, _⟩
    dsimp only at hp
    subst hp
    unfold tensorCNormAt
    rw [← cylinderModelMetric_eq_cylinderMetric_sec15,
      ← earlySeedFrame_sum_sq_eq_normSq0S (regNorthPole, t) (1 + 0)]
    have hsum :
        ∑ I : Fin (1 + 0) → Fin 4,
          ((CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderModelMetric 1
              regRotatingOneForm 0 (regNorthPole, t))
            (fun r => earlySeedFrame (I r) (regNorthPole, t))) ^ 2 = 1 := by
      have hcard :
          ∑ I : Fin 1 → Fin 4,
            (regRotatingOneForm (regNorthPole, t)
              (fun r => earlySeedFrame (I r) (regNorthPole, t))) ^ 2 =
          ∑ i : Fin 4,
            (regRotatingOneForm (regNorthPole, t)
              (fun _ => earlySeedFrame i (regNorthPole, t))) ^ 2 := by
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ fun I => ?_
        exact congrArg (· ^ 2) (congrArg _ (by funext r; fin_cases r; rfl))
      change ∑ I : Fin 1 → Fin 4,
          (regRotatingOneForm (regNorthPole, t)
            (fun r => earlySeedFrame (I r) (regNorthPole, t))) ^ 2 = 1
      rw [hcard, Fin.sum_univ_four]
      simp only [regRotatingOneForm_eval_northPole t]
      norm_num
    rw [hsum, Real.sqrt_one]
  -- Part 2: one-form parallel-transport Hölder seminorm strictly positive on `K`
  have h1_holder_pos : 0 < tensorHolderSeminormOn K 1 0 α regRotatingOneForm := by
    have hdiff_norm : ∀ t₁ t₂ : ℝ,
        normSq0S (I := CylinderModel) cylinderMetric (regNorthPole, t₂) (1 + 0)
          (cylParallelTransportTensor (regNorthPole, t₁) (regNorthPole, t₂) (1 + 0)
              (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric 1
                regRotatingOneForm 0 (regNorthPole, t₁)) -
            CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric 1
              regRotatingOneForm 0 (regNorthPole, t₂)) =
        (Real.cos t₁ - Real.cos t₂) ^ 2 + (Real.sin t₁ - Real.sin t₂) ^ 2 := by
      intro t₁ t₂
      rw [cylParallelTransportTensor_same_sphere regNorthPole t₁ t₂ (1 + 0)]
      rw [← cylinderModelMetric_eq_cylinderMetric_sec15,
        ← earlySeedFrame_sum_sq_eq_normSq0S (regNorthPole, t₂) (1 + 0)]
      let T₁ : Tensor0SSpace 1 CylinderModel (regNorthPole, t₂) :=
        regRotatingOneForm (regNorthPole, t₁)
      have hcard :
          ∑ I : Fin 1 → Fin 4,
            ((T₁ - regRotatingOneForm (regNorthPole, t₂))
              (fun r => earlySeedFrame (I r) (regNorthPole, t₂))) ^ 2 =
          ∑ i : Fin 4,
            ((T₁ - regRotatingOneForm (regNorthPole, t₂))
              (fun _ => earlySeedFrame i (regNorthPole, t₂))) ^ 2 := by
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ fun I => ?_
        exact congrArg (· ^ 2) (congrArg _ (by funext r; fin_cases r; rfl))
      change ∑ I : Fin 1 → Fin 4,
          ((T₁ - regRotatingOneForm (regNorthPole, t₂))
            (fun r => earlySeedFrame (I r) (regNorthPole, t₂))) ^ 2 = _
      rw [hcard, Fin.sum_univ_four]
      have heval : ∀ i : Fin 4,
          (T₁ - regRotatingOneForm (regNorthPole, t₂))
              (fun _ => earlySeedFrame i (regNorthPole, t₂)) =
            (Real.cos t₁ - Real.cos t₂) * (if i = 0 then 1 else 0) +
              (Real.sin t₁ - Real.sin t₂) * (if i = 3 then 1 else 0) := by
        intro i
        have h1 : T₁ (fun _ => earlySeedFrame i (regNorthPole, t₂)) =
            regRotatingOneForm (regNorthPole, t₁)
              (fun _ => earlySeedFrame i (regNorthPole, t₁)) := by
          dsimp only [T₁]
          congr 1
          funext _
          exact earlySeedFrame_northPole_indep_t t₁ t₂ i
        change T₁ (fun _ => earlySeedFrame i (regNorthPole, t₂)) -
            regRotatingOneForm (regNorthPole, t₂)
              (fun _ => earlySeedFrame i (regNorthPole, t₂)) = _
        rw [h1, regRotatingOneForm_eval_northPole t₁ i, regRotatingOneForm_eval_northPole t₂ i]
        ring
      simp only [heval]
      norm_num
    have hbdd : BddAbove {q : ℝ | ∃ x : Cylinder, x ∈ K ∧ ∃ y : Cylinder, y ∈ K ∧ x ≠ y ∧
        (riemannianEDistOf cylinderMetric x y).toReal ≤ 1 ∧
        q = Real.sqrt (normSq0S (I := CylinderModel) cylinderMetric y (1 + 0)
          (cylParallelTransportTensor x y (1 + 0)
              (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric 1
                regRotatingOneForm 0 x) -
            CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric 1
              regRotatingOneForm 0 y)) /
          (riemannianEDistOf cylinderMetric x y).toReal ^ α} := by
      refine ⟨Real.sqrt 2, ?_⟩
      rintro q ⟨⟨p₁, t₁⟩, ⟨hp₁, ht₁⟩, ⟨p₂, t₂⟩, ⟨hp₂, ht₂⟩, hne, hd1, rfl⟩
      dsimp only at hp₁ hp₂ ht₁ ht₂
      subst hp₁ hp₂
      have hdist : (riemannianEDistOf cylinderMetric (regNorthPole, t₁) (regNorthPole, t₂)).toReal =
          |t₁ - t₂| := by
        rw [cylinderMetric_edist_northPole, ENNReal.toReal_ofReal (abs_nonneg _)]
      have htne : t₁ ≠ t₂ := fun h => hne (by rw [h])
      have habs_pos : 0 < |t₁ - t₂| := abs_pos.mpr (sub_ne_zero.mpr htne)
      have habs_le1 : |t₁ - t₂| ≤ 1 := by rwa [hdist] at hd1
      rw [hdiff_norm t₁ t₂, hdist]
      have hcos_lip : |Real.cos t₁ - Real.cos t₂| ≤ |t₁ - t₂| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul t₁ t₂
      have hsin_lip : |Real.sin t₁ - Real.sin t₂| ≤ |t₁ - t₂| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul t₁ t₂
      have hnum : Real.sqrt ((Real.cos t₁ - Real.cos t₂) ^ 2 + (Real.sin t₁ - Real.sin t₂) ^ 2) ≤
          Real.sqrt 2 * |t₁ - t₂| := by
        have hsq : (Real.cos t₁ - Real.cos t₂) ^ 2 + (Real.sin t₁ - Real.sin t₂) ^ 2 ≤
            2 * |t₁ - t₂| ^ 2 := by
          have h1 : (Real.cos t₁ - Real.cos t₂) ^ 2 ≤ |t₁ - t₂| ^ 2 := by
            rw [← sq_abs (Real.cos t₁ - Real.cos t₂)]
            exact pow_le_pow_left₀ (abs_nonneg _) hcos_lip 2
          have h2 : (Real.sin t₁ - Real.sin t₂) ^ 2 ≤ |t₁ - t₂| ^ 2 := by
            rw [← sq_abs (Real.sin t₁ - Real.sin t₂)]
            exact pow_le_pow_left₀ (abs_nonneg _) hsin_lip 2
          nlinarith [sq_nonneg |t₁ - t₂|]
        calc Real.sqrt ((Real.cos t₁ - Real.cos t₂) ^ 2 + (Real.sin t₁ - Real.sin t₂) ^ 2)
            ≤ Real.sqrt (2 * |t₁ - t₂| ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt 2 * |t₁ - t₂| := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (abs_nonneg _)]
      have hden_ge : |t₁ - t₂| ≤ |t₁ - t₂| ^ α := by
        have h1 : |t₁ - t₂| ^ (1 : ℝ) ≤ |t₁ - t₂| ^ α :=
          Real.rpow_le_rpow_of_exponent_ge habs_pos habs_le1 hα1.le
        simpa using h1
      have hden_pos : 0 < |t₁ - t₂| ^ α := Real.rpow_pos_of_pos habs_pos α
      rw [div_le_iff₀ hden_pos]
      exact hnum.trans (mul_le_mul_of_nonneg_left hden_ge (Real.sqrt_nonneg 2))
    have hmem :
        Real.sqrt (2 - 2 * Real.cos 1) ∈
          {q : ℝ | ∃ x : Cylinder, x ∈ K ∧ ∃ y : Cylinder, y ∈ K ∧ x ≠ y ∧
            (riemannianEDistOf cylinderMetric x y).toReal ≤ 1 ∧
            q = Real.sqrt (normSq0S (I := CylinderModel) cylinderMetric y (1 + 0)
              (cylParallelTransportTensor x y (1 + 0)
                  (CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric 1
                    regRotatingOneForm 0 x) -
                CheegerGromovCompactness.iterCov (I := CylinderModel) cylinderMetric 1
                  regRotatingOneForm 0 y)) /
              (riemannianEDistOf cylinderMetric x y).toReal ^ α} := by
      refine ⟨(regNorthPole, 0), ⟨rfl, left_mem_Icc.mpr zero_le_one⟩,
        (regNorthPole, 1), ⟨rfl, right_mem_Icc.mpr zero_le_one⟩,
        by intro h; have := congrArg Prod.snd h; norm_num at this, ?_, ?_⟩
      · rw [cylinderMetric_edist_northPole, ENNReal.toReal_ofReal (abs_nonneg _)]; norm_num
      · rw [hdiff_norm 0 1, cylinderMetric_edist_northPole, ENNReal.toReal_ofReal (abs_nonneg _)]
        norm_num
        congr 1
        have hsc := Real.sin_sq_add_cos_sq 1
        nlinarith
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr h1mcos_pos) (le_csSup hbdd hmem)
  -- Part 3: metric perturbation constant length on `K`
  have h2_diff_eq : ∀ z : Cylinder,
      CheegerGromovCompactness.metricDiffCovDerivAt (I := CylinderModel) 0
        regRotatingMetric cylinderMetric cylinderMetric z =
      regRotatingTwoTensor z := by
    intro z
    ext v
    have hv : v = vec2 (v 0) (v 1) := by funext i; fin_cases i <;> rfl
    rw [hv]
    change (metricTensorField (I := CylinderModel) regRotatingMetric z) (vec2 (v 0) (v 1)) -
      (metricTensorField (I := CylinderModel) cylinderMetric z) (vec2 (v 0) (v 1)) =
      regRotatingTwoTensor z (vec2 (v 0) (v 1))
    rw [metricTensorField_apply, metricTensorField_apply]
    dsimp only [regRotatingMetric]
    rw [SymmTensor02Field.toSmoothRiemannianMetric_inner]
    change (metricTensorField (I := CylinderModel) cylinderMetric + regRotatingTwoTensor) z
        (vec2 (v 0) (v 1)) - cylinderMetric.inner z (v 0) (v 1) =
      regRotatingTwoTensor z (vec2 (v 0) (v 1))
    rw [ContMDiffSection.coe_add, Pi.add_apply, add_apply, metricTensorField_apply]
    change cylinderMetric.inner z (v 0) (v 1) + regRotatingTwoTensor z (vec2 (v 0) (v 1)) -
        cylinderMetric.inner z (v 0) (v 1) =
      regRotatingTwoTensor z (vec2 (v 0) (v 1))
    ring
  have h2_eval : ∀ (t : ℝ) (i j : Fin 4),
      regRotatingTwoTensor (regNorthPole, t)
          (fun r => earlySeedFrame (![i, j] r) (regNorthPole, t)) =
        (1 / 4 : ℝ) *
          (Real.cos t * ((if i = 0 then 1 else 0) * (if j = 0 then 1 else 0) -
              (if i = 3 then 1 else 0) * (if j = 3 then 1 else 0)) +
            Real.sin t * ((if i = 0 then 1 else 0) * (if j = 3 then 1 else 0) +
              (if i = 3 then 1 else 0) * (if j = 0 then 1 else 0))) := by
    intro t i j
    have hfun : (fun r : Fin 2 => earlySeedFrame (![i, j] r) (regNorthPole, t)) =
        ![earlySeedFrame i (regNorthPole, t), earlySeedFrame j (regNorthPole, t)] := by
      funext r; fin_cases r <;> rfl
    have hf1 : ∀ k : Fin 4,
        ![earlySeedFrame k (regNorthPole, t)] =
          (fun _ : Fin 1 => earlySeedFrame k (regNorthPole, t)) := by
      intro k; funext r; fin_cases r; rfl
    rw [hfun, regRotatingTwoTensor_apply, hf1 i, hf1 j,
      regEta1Form_eval_northPole t i, regEta1Form_eval_northPole t j,
      regDxForm_eval_northPole t i, regDxForm_eval_northPole t j]
  have h2_const : ∀ z ∈ K,
      CheegerGromovCompactness.metricDerivNorm (I := CylinderModel) 0
        regRotatingMetric cylinderMetric cylinderMetric z = Real.sqrt 2 / 4 := by
    rintro ⟨p, t⟩ ⟨hp, _⟩
    dsimp only at hp
    subst hp
    unfold CheegerGromovCompactness.metricDerivNorm
    rw [h2_diff_eq (regNorthPole, t), ← cylinderModelMetric_eq_cylinderMetric_sec15,
      ← earlySeedFrame_sum_sq_eq_normSq0S (regNorthPole, t) (0 + 2)]
    have hsum :
        ∑ I : Fin 2 → Fin 4,
          (regRotatingTwoTensor (regNorthPole, t)
            (fun r => earlySeedFrame (I r) (regNorthPole, t))) ^ 2 = 2 / 16 := by
      have hpair :
          ∑ I : Fin 2 → Fin 4,
            (regRotatingTwoTensor (regNorthPole, t)
              (fun r => earlySeedFrame (I r) (regNorthPole, t))) ^ 2 =
          ∑ p : Fin 4 × Fin 4,
            (regRotatingTwoTensor (regNorthPole, t)
              (fun r => earlySeedFrame (![p.1, p.2] r) (regNorthPole, t))) ^ 2 := by
        refine Fintype.sum_equiv
          { toFun := fun I => (I 0, I 1)
            invFun := fun p => ![p.1, p.2]
            left_inv := fun I => by funext r; fin_cases r <;> rfl
            right_inv := fun ⟨a, b⟩ => rfl } _ _ fun I => ?_
        exact congrArg (· ^ 2) (congrArg _ (by funext r; fin_cases r <;> rfl))
      rw [hpair, Fintype.sum_prod_type]
      simp only [h2_eval t, Fin.sum_univ_four]
      norm_num
      have hsc := Real.sin_sq_add_cos_sq t
      linarith
    rw [hsum, Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  -- Part 4: metric parallel-transport Hölder seminorm strictly positive on `K`
  have h2_holder_pos : 0 < metricHolderSeminormWith cylinderMetric K 0 α regRotatingMetric := by
    have hdiff_norm : ∀ t₁ t₂ : ℝ,
        normSq0S (I := CylinderModel) cylinderMetric (regNorthPole, t₂) (0 + 2)
          (cylParallelTransportTensor (regNorthPole, t₁) (regNorthPole, t₂) (0 + 2)
              (CheegerGromovCompactness.metricDiffCovDerivAt (I := CylinderModel) 0
                regRotatingMetric cylinderMetric cylinderMetric (regNorthPole, t₁)) -
            CheegerGromovCompactness.metricDiffCovDerivAt (I := CylinderModel) 0
              regRotatingMetric cylinderMetric cylinderMetric (regNorthPole, t₂)) =
        (1 / 8 : ℝ) * ((Real.cos t₁ - Real.cos t₂) ^ 2 + (Real.sin t₁ - Real.sin t₂) ^ 2) := by
      intro t₁ t₂
      rw [h2_diff_eq, h2_diff_eq, cylParallelTransportTensor_same_sphere regNorthPole t₁ t₂ (0 + 2),
        ← cylinderModelMetric_eq_cylinderMetric_sec15,
        ← earlySeedFrame_sum_sq_eq_normSq0S (regNorthPole, t₂) (0 + 2)]
      let A₁ : Tensor0SSpace 2 CylinderModel (regNorthPole, t₂) :=
        regRotatingTwoTensor (regNorthPole, t₁)
      have hpair :
          ∑ I : Fin 2 → Fin 4,
            ((A₁ - regRotatingTwoTensor (regNorthPole, t₂))
              (fun r => earlySeedFrame (I r) (regNorthPole, t₂))) ^ 2 =
          ∑ p : Fin 4 × Fin 4,
            ((A₁ - regRotatingTwoTensor (regNorthPole, t₂))
              (fun r => earlySeedFrame (![p.1, p.2] r) (regNorthPole, t₂))) ^ 2 := by
        refine Fintype.sum_equiv
          { toFun := fun I => (I 0, I 1)
            invFun := fun p => ![p.1, p.2]
            left_inv := fun I => by funext r; fin_cases r <;> rfl
            right_inv := fun ⟨a, b⟩ => rfl } _ _ fun I => ?_
        exact congrArg (· ^ 2) (congrArg _ (by funext r; fin_cases r <;> rfl))
      change ∑ I : Fin 2 → Fin 4,
          ((A₁ - regRotatingTwoTensor (regNorthPole, t₂))
            (fun r => earlySeedFrame (I r) (regNorthPole, t₂))) ^ 2 = _
      rw [hpair, Fintype.sum_prod_type]
      have hsub_eval : ∀ i j : Fin 4,
          (A₁ - regRotatingTwoTensor (regNorthPole, t₂))
              (fun r => earlySeedFrame (![i, j] r) (regNorthPole, t₂)) =
            regRotatingTwoTensor (regNorthPole, t₁)
              (fun r => earlySeedFrame (![i, j] r) (regNorthPole, t₁)) -
            regRotatingTwoTensor (regNorthPole, t₂)
              (fun r => earlySeedFrame (![i, j] r) (regNorthPole, t₂)) := by
        intro i j
        change A₁ (fun r => earlySeedFrame (![i, j] r) (regNorthPole, t₂)) -
            regRotatingTwoTensor (regNorthPole, t₂)
              (fun r => earlySeedFrame (![i, j] r) (regNorthPole, t₂)) = _
        dsimp only [A₁]
        congr 2
        funext r
        exact earlySeedFrame_northPole_indep_t t₁ t₂ (![i, j] r)
      simp only [hsub_eval, h2_eval, Fin.sum_univ_four]
      norm_num
      ring
    have hbdd : BddAbove {q : ℝ | ∃ x : Cylinder, x ∈ K ∧ ∃ y : Cylinder, y ∈ K ∧ x ≠ y ∧
        (riemannianEDistOf cylinderMetric x y).toReal ≤ 1 ∧
        q = Real.sqrt (normSq0S (I := CylinderModel) cylinderMetric y (0 + 2)
          (cylParallelTransportTensor x y (0 + 2)
              (CheegerGromovCompactness.metricDiffCovDerivAt (I := CylinderModel) 0
                regRotatingMetric cylinderMetric cylinderMetric x) -
            CheegerGromovCompactness.metricDiffCovDerivAt (I := CylinderModel) 0
              regRotatingMetric cylinderMetric cylinderMetric y)) /
          (riemannianEDistOf cylinderMetric x y).toReal ^ α} := by
      refine ⟨1, ?_⟩
      rintro q ⟨⟨p₁, t₁⟩, ⟨hp₁, ht₁⟩, ⟨p₂, t₂⟩, ⟨hp₂, ht₂⟩, hne, hd1, rfl⟩
      dsimp only at hp₁ hp₂ ht₁ ht₂
      subst hp₁ hp₂
      have hdist : (riemannianEDistOf cylinderMetric (regNorthPole, t₁) (regNorthPole, t₂)).toReal =
          |t₁ - t₂| := by
        rw [cylinderMetric_edist_northPole, ENNReal.toReal_ofReal (abs_nonneg _)]
      have htne : t₁ ≠ t₂ := fun h => hne (by rw [h])
      have habs_pos : 0 < |t₁ - t₂| := abs_pos.mpr (sub_ne_zero.mpr htne)
      have habs_le1 : |t₁ - t₂| ≤ 1 := by rwa [hdist] at hd1
      rw [hdiff_norm t₁ t₂, hdist]
      have hcos_lip : |Real.cos t₁ - Real.cos t₂| ≤ |t₁ - t₂| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul t₁ t₂
      have hsin_lip : |Real.sin t₁ - Real.sin t₂| ≤ |t₁ - t₂| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul t₁ t₂
      have hnum :
          Real.sqrt ((1 / 8 : ℝ) *
            ((Real.cos t₁ - Real.cos t₂) ^ 2 + (Real.sin t₁ - Real.sin t₂) ^ 2)) ≤ |t₁ - t₂| := by
        have hsq : (1 / 8 : ℝ) *
            ((Real.cos t₁ - Real.cos t₂) ^ 2 + (Real.sin t₁ - Real.sin t₂) ^ 2) ≤
            |t₁ - t₂| ^ 2 := by
          have h1 : (Real.cos t₁ - Real.cos t₂) ^ 2 ≤ |t₁ - t₂| ^ 2 := by
            rw [← sq_abs (Real.cos t₁ - Real.cos t₂)]
            exact pow_le_pow_left₀ (abs_nonneg _) hcos_lip 2
          have h2 : (Real.sin t₁ - Real.sin t₂) ^ 2 ≤ |t₁ - t₂| ^ 2 := by
            rw [← sq_abs (Real.sin t₁ - Real.sin t₂)]
            exact pow_le_pow_left₀ (abs_nonneg _) hsin_lip 2
          nlinarith [sq_nonneg |t₁ - t₂|]
        calc _ ≤ Real.sqrt (|t₁ - t₂| ^ 2) := Real.sqrt_le_sqrt hsq
          _ = |t₁ - t₂| := Real.sqrt_sq (abs_nonneg _)
      have hden_ge : |t₁ - t₂| ≤ |t₁ - t₂| ^ α := by
        have h1 : |t₁ - t₂| ^ (1 : ℝ) ≤ |t₁ - t₂| ^ α :=
          Real.rpow_le_rpow_of_exponent_ge habs_pos habs_le1 hα1.le
        simpa using h1
      have hden_pos : 0 < |t₁ - t₂| ^ α := Real.rpow_pos_of_pos habs_pos α
      rw [div_le_iff₀ hden_pos, one_mul]
      exact hnum.trans hden_ge
    have hmem :
        Real.sqrt ((1 / 8 : ℝ) * (2 - 2 * Real.cos 1)) ∈
          {q : ℝ | ∃ x : Cylinder, x ∈ K ∧ ∃ y : Cylinder, y ∈ K ∧ x ≠ y ∧
            (riemannianEDistOf cylinderMetric x y).toReal ≤ 1 ∧
            q = Real.sqrt (normSq0S (I := CylinderModel) cylinderMetric y (0 + 2)
              (cylParallelTransportTensor x y (0 + 2)
                  (CheegerGromovCompactness.metricDiffCovDerivAt (I := CylinderModel) 0
                    regRotatingMetric cylinderMetric cylinderMetric x) -
                CheegerGromovCompactness.metricDiffCovDerivAt (I := CylinderModel) 0
                  regRotatingMetric cylinderMetric cylinderMetric y)) /
              (riemannianEDistOf cylinderMetric x y).toReal ^ α} := by
      refine ⟨(regNorthPole, 0), ⟨rfl, left_mem_Icc.mpr zero_le_one⟩,
        (regNorthPole, 1), ⟨rfl, right_mem_Icc.mpr zero_le_one⟩,
        by intro h; have := congrArg Prod.snd h; norm_num at this, ?_, ?_⟩
      · rw [cylinderMetric_edist_northPole, ENNReal.toReal_ofReal (abs_nonneg _)]; norm_num
      · rw [hdiff_norm 0 1, cylinderMetric_edist_northPole, ENNReal.toReal_ofReal (abs_nonneg _)]
        norm_num
        congr 1
        have hsc := Real.sin_sq_add_cos_sq 1
        nlinarith
    have hpos_val : 0 < (1 / 8 : ℝ) * (2 - 2 * Real.cos 1) := by linarith
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr hpos_val) (le_csSup hbdd hmem)
  refine ⟨h1_const, fun x hx y hy => by rw [h1_const x hx, h1_const y hy, sub_self, abs_zero],
    h1_holder_pos, h2_const,
    fun x hx y hy => by rw [h2_const x hx, h2_const y hy, sub_self, abs_zero], h2_holder_pos⟩

end CylinderModelAndMarkingRegressions

#print axioms GenericTypeI.isTargetTensionFieldCyl_unfold
#print axioms GenericTypeI.isTargetTensionFieldCyl_identity_iff
#print axioms GenericTypeI.fastIsHarmonicMapHeatFlow_unfold
#print axioms GenericTypeI.productHeatKernel_integrable_offDiagonal
#print axioms GenericTypeI.productHeatDuhamel_unfold
#print axioms GenericTypeI.productHeatTensorComponent_unfold
#print axioms GenericTypeI.seededScalarRemainder_unfold
#print axioms GenericTypeI.seededTensorRemainder_unfold
#print axioms GenericTypeI.seededRemainder_unfold
#print axioms GenericTypeI.initialScalarRemainder_unfold
#print axioms GenericTypeI.axialExpansionRemainder_unfold
#print axioms GenericTypeI.sliceScalarMeasurementMax_unfold
#print axioms GenericTypeI.shiftedChartPullback_zero
#print axioms GenericTypeI.isChartClockPerturbation_zero_iff
#print axioms GenericTypeI.isChartClockPerturbation_ne_zero_iff
#print axioms GenericTypeI.isChartClockPerturbation_zero_nonvacuous
#print axioms GenericTypeI.roundCylinder_scaleMetric_hasDerivAt
#print axioms GenericTypeI.propFixedSourceExclusion_unfold
#print axioms GenericTypeI.stoppedChartData_chart0_inj
#print axioms GenericTypeI.stoppedChartData_chart1_inj
#print axioms GenericTypeI.stoppedChartData_xi_unique
#print axioms GenericTypeI.F_proj_tube_deck_inj
#print axioms GenericTypeI.F_refl_tube_deck_inj
#print axioms GenericTypeI.F_proj_not_ordinary_inj
#print axioms GenericTypeI.F_refl_not_ordinary_inj
#print axioms GenericTypeI.F_proj_xi_unique
#print axioms GenericTypeI.F_refl_xi_unique
#print axioms GenericTypeI.quotient_xi_nonzero_and_zero_orbit_regression
#print axioms GenericTypeI.isL2Tensor_cylinderSphereTensor
#print axioms GenericTypeI.l2NormTensor_cylinderSphereTensor
#print axioms GenericTypeI.xhom_nonzero_pos_l2Norm_regression
#print axioms GenericTypeI.growingSphereTensor_not_isL2_and_zero_bochner
#print axioms GenericTypeI.chartTensionGen_id_apply
#print axioms GenericTypeI.cylinderTensionVecGen_eq_tensionVecGen
#print axioms GenericTypeI.tensionVecGen_id_eq_zero
#print axioms GenericTypeI.cylinderTensionVecGen_id_eq_zero
#print axioms GenericTypeI.targetTensionFieldCyl_identity_zero
#print axioms GenericTypeI.cylinderGaussianWeightedIdentityTension_ne_zero
#print axioms GenericTypeI.lineGaussianWeightedTension_eq
#print axioms GenericTypeI.lineGaussianWeightedTension_ne_zero
#print axioms GenericTypeI.HarmonicComparisonMap.toFun_u
#print axioms GenericTypeI.HarmonicComparisonMap.u_uInv
#print axioms GenericTypeI.F_prod_isQuotientTubeEmbedding
#print axioms GenericTypeI.F_prod_not_projective
#print axioms GenericTypeI.F_prod_not_reflected
#print axioms GenericTypeI.F_proj_isQuotientTubeEmbedding
#print axioms GenericTypeI.F_proj_not_product
#print axioms GenericTypeI.F_proj_not_reflected
#print axioms GenericTypeI.F_refl_isQuotientTubeEmbedding
#print axioms GenericTypeI.F_refl_not_product
#print axioms GenericTypeI.F_refl_not_projective
#print axioms GenericTypeI.three_cylinder_models_distinguished
#print axioms GenericTypeI.reflectedPlaneClass_double_cover_regression
#print axioms GenericTypeI.chartResponseFunctionals_uniqueness_regression
#print axioms GenericTypeI.signed_witnesses_same_ambient_point
#print axioms GenericTypeI.cylACoeff_denom_cylinderMetric_tendsto_two
#print axioms GenericTypeI.cylACoeff_denom_cylinderMetric_eventually_ne_zero
#print axioms GenericTypeI.defaultExponents_arbitrary_threshold
#print axioms GenericTypeI.defaultExponents_threshold_ten_test
#print axioms GenericTypeI.scalarTestPair_psiNormalized_response_regression
#print axioms GenericTypeI.thetaFromClock_annihilates_clock
#print axioms GenericTypeI.isChartResponseFunctionals_pins_reflectedCoeff
#print axioms GenericTypeI.defaultExponentsWith_orders_strict_regression
#print axioms GenericTypeI.rotating_constant_length_oneForm_and_metric_holder_regression

end GenericTypeI

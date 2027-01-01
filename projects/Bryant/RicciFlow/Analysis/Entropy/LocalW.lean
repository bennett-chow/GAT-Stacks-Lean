/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompactEnergy
import DifferentialGeometry.Geometry.Curvature.Metric.Defs

/-! # The actual unnormalized compact-test entropy functional -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Entropy
open RicciFlow.Analysis.Sobolev
private theorem integral_four_terms {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c d : X → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hd : Integrable d μ) :
    (∫ x, a x + b x - c x - d x ∂μ) =
      (∫ x, a x ∂μ) + (∫ x, b x ∂μ) - (∫ x, c x ∂μ) - ∫ x, d x ∂μ := by
  rw [integral_sub (f := fun x => a x + b x - c x) (g := d) ((ha.add hb).sub hc) hd,
    integral_sub (f := fun x => a x + b x) (g := c) (ha.add hb) hc,
    integral_add ha hb]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The local entropy density uses the actual gradient and scalar curvature of
one metric. Its continuous entropy convention includes zero tests. -/
def localWDensity (g : SmoothRiemannianMetric I M) (f : M → ℝ) (τ : ℝ) (x : M) : ℝ :=
  4 * τ * g.inner x (gradientFun g f x) (gradientFun g f x) +
    τ * metricScalarAt g x * f x ^ 2 - f x ^ 2 * Real.log (f x ^ 2) -
    ((Module.finrank ℝ E : ℝ) + (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * τ)) *
      f x ^ 2

/-- The unnormalized local entropy functional. No division by mass is used. -/
def localW (g : SmoothRiemannianMetric I M) (f : M → ℝ) (τ : ℝ) : ℝ :=
  ∫ x, localWDensity g f τ x ∂riemannianVolumeMeasure (I := I) (M := M) g

omit [I.Boundaryless] in
/-- The scalar-curvature term is integrable for every continuous compact test. -/
theorem integrable_scalar_mul_sq (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => metricScalarAt g x * f x ^ 2)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hs : HasCompactSupport (fun x => f x ^ 2) :=
    hc.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num)
  exact ((metricScalar_smooth g).continuous.mul (hf.pow 2)).integrable_of_hasCompactSupport
    (μ := μ) hs.mul_left

/-- Compact chartwise locally Lipschitz tests have an integrable actual entropy
density and the exact separated finite-integral formula. -/
theorem localW_integrable_and_eq (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport f) (τ : ℝ) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    Integrable (localWDensity g f τ) μ ∧
    localW g f τ =
      4 * τ * (∫ x, g.inner x (gradientFun g f x) (gradientFun g f x) ∂μ) +
      τ * (∫ x, metricScalarAt g x * f x ^ 2 ∂μ) -
      (∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂μ) -
      ((Module.finrank ℝ E : ℝ) + (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * τ)) *
        (∫ x, f x ^ 2 ∂μ) := by
  dsimp only
  obtain ⟨he, hm, ht⟩ := integrable_energy_mass_entropy g hf hc
  have hr := integrable_scalar_mul_sq g (continuous_of_chart_locallyLipschitz hf) hc
  have hri : Integrable (fun x => τ * metricScalarAt g x * f x ^ 2)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    simpa only [mul_assoc] using hr.const_mul τ
  refine ⟨(((he.const_mul (4 * τ)).add hri).sub ht).sub (hm.const_mul _), ?_⟩
  have heq := integral_four_terms (he.const_mul (4 * τ)) hri ht
    (hm.const_mul ((Module.finrank ℝ E : ℝ) +
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * τ)))
  simpa only [localW, localWDensity, mul_assoc τ, integral_const_mul] using heq

omit [I.Boundaryless] in
/-- A scalar lower bound is needed only on the support region of the test. -/
theorem integral_scalar_mul_sq_ge (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) {U : Set M} (hs : tsupport f ⊆ U)
    {κ : ℝ} (hR : ∀ x ∈ U, -κ ≤ metricScalarAt g x) :
    -κ * (∫ x, f x ^ 2 ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ∫ x, metricScalarAt g x * f x ^ 2 ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hsquare : HasCompactSupport (fun x => f x ^ 2) :=
    hc.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num)
  have hi : Integrable (fun x => f x ^ 2) μ :=
    (hf.pow 2).integrable_of_hasCompactSupport (μ := μ) hsquare
  rw [← integral_const_mul]
  apply integral_mono (hi.const_mul _) (integrable_scalar_mul_sq g hf hc)
  intro x
  by_cases hx : x ∈ tsupport f
  · exact mul_le_mul_of_nonneg_right (hR x (hs hx)) (sq_nonneg _)
  · simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]

end RicciFlow.Analysis.Entropy

/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.ConditionalGradientEnergy

/-! Stability of the actual quarter-mean squared-distance-defect normalization.
Small scalar and gradient-energy errors on the same conditional observation
control the change in normalization, also for varying observation domains. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator
open RicciFlow.Analysis.Integration RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- The actual quarter-mean defect correction is stable under simultaneous
scalar and gradient-energy errors on the same conditional observation. -/
theorem meanSquaredDistanceDefect_normalization_sub_le
    (g : SmoothRiemannianMetric I M) {μ : Measure M} {U : Set M} (hU : IsOpen U)
    (hU0 : μ U ≠ 0) (hUfin : μ U ≠ ⊤)
    {f h : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U) (hfscalar : IntegrableOn f U μ)
    (hfi : IntegrableOn (normGradSqFun g f) U μ)
    (hwi : IntegrableOn (normGradSqFun g (fun y => h y - f y)) U μ)
    {F W ε : ℝ} (hF : (∫ x, normGradSqFun g f x ∂μ[|U]) ≤ F)
    (hW : (∫ x, normGradSqFun g (fun y => h y - f y) x ∂μ[|U]) ≤ W)
    (hε : ∀ x ∈ U, |h x - f x| ≤ ε) :
    ∀ x ∈ U, |(h x + (∫ y, squaredDistanceDefect g h y ∂μ[|U]) / 4) -
      (f x + (∫ y, squaredDistanceDefect g f y ∂μ[|U]) / 4)| ≤
        2 * ε + Real.sqrt (2 * (3 * F + 2 * W) * W) / 4 := by
  let P := μ[|U]
  let : IsProbabilityMeasure P := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hU0 hUfin
  have hvalue : IntegrableOn (fun x => h x - f x) U μ :=
    IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hUfin)
      ((hh.sub hf).continuousOn.aestronglyMeasurable hU.measurableSet) ε
      ((ae_restrict_mem hU.measurableSet).mono (fun x hx => by
        simpa only [Real.norm_eq_abs] using hε x hx))
  have hhscalar : IntegrableOn h U μ := by
    apply (hfscalar.add hvalue).congr
    filter_upwards [] with x
    change f x + (h x - f x) = h x
    ring
  have hfc : Integrable f P := hfscalar.smul_measure (ENNReal.inv_ne_top.mpr hU0)
  have hhc : Integrable h P := hhscalar.smul_measure (ENNReal.inv_ne_top.mpr hU0)
  have hwc : Integrable (fun x => h x - f x) P :=
    hvalue.smul_measure (ENNReal.inv_ne_top.mpr hU0)
  have hmeanvalue : |(∫ x, h x ∂P) - ∫ x, f x ∂P| ≤ ε := by
    have hb := integral_mono_ae hwc.abs (integrable_const ε)
      (ProbabilityTheory.ae_cond_of_forall_mem hU.measurableSet hε)
    simp only [integral_const, probReal_univ, one_smul] at hb
    rw [← integral_sub hhc hfc]
    exact abs_integral_le_integral_abs.trans hb
  have hgi := (average_normGradSq_le_input_add_difference g hU hf hh hfi hwi).1
  have hfic : Integrable (normGradSqFun g f) P := hfi.smul_measure (ENNReal.inv_ne_top.mpr hU0)
  have hhic : Integrable (normGradSqFun g h) P := hgi.smul_measure (ENNReal.inv_ne_top.mpr hU0)
  have hmeanf : (∫ x, squaredDistanceDefect g f x ∂P) =
      (∫ x, normGradSqFun g f x ∂P) - 4 * ∫ x, f x ∂P := by
    unfold squaredDistanceDefect
    rw [integral_sub hfic (hfc.const_mul 4), integral_const_mul]
  have hmeanh : (∫ x, squaredDistanceDefect g h x ∂P) =
      (∫ x, normGradSqFun g h x ∂P) - 4 * ∫ x, h x ∂P := by
    unfold squaredDistanceDefect
    rw [integral_sub hhic (hhc.const_mul 4), integral_const_mul]
  have hmeanenergy := Real.abs_le_sqrt
    (conditional_normGradSq_energy_difference_sq_le g hU hU0 hf hh hfi hwi hF hW)
  change |(∫ x, normGradSqFun g h x ∂P) - ∫ x, normGradSqFun g f x ∂P| ≤ _ at hmeanenergy
  intro x hx
  change |(h x + (∫ y, squaredDistanceDefect g h y ∂P) / 4) -
    (f x + (∫ y, squaredDistanceDefect g f y ∂P) / 4)| ≤ _
  rw [hmeanh, hmeanf]
  obtain ⟨hvlo, hvhi⟩ := abs_le.mp hmeanvalue
  obtain ⟨helo, hehi⟩ := abs_le.mp hmeanenergy
  obtain ⟨hxlo, hxhi⟩ := abs_le.mp (hε x hx)
  apply abs_le.mpr
  constructor <;> linarith only [hvlo, hvhi, helo, hehi, hxlo, hxhi]

/-- Vanishing scalar and gradient errors give uniform convergence of the actual
quarter-mean normalizations on varying observation domains.  No approximation
maps, singular gradients, or geometric convergence are asserted here. -/
theorem meanSquaredDistanceDefect_normalization_uniform_error_tendsto_zero
    {ι : Type*} (N : ι → Type*)
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, MeasurableSpace (N i)] [∀ i, BorelSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i)) (μ : ∀ i, Measure (N i))
    (U : ∀ i, Set (N i)) (hU : ∀ i, IsOpen (U i))
    (hU0 : ∀ i, μ i (U i) ≠ 0) (hUfin : ∀ i, μ i (U i) ≠ ⊤)
    (f h : ∀ i, N i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (U i))
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (U i))
    (hfscalar : ∀ i, IntegrableOn (f i) (U i) (μ i))
    (hfi : ∀ i, IntegrableOn (normGradSqFun (g i) (f i)) (U i) (μ i))
    (hwi : ∀ i, IntegrableOn (normGradSqFun (g i) (fun y => h i y - f i y)) (U i) (μ i))
    {F : ℝ} {W ε : ι → ℝ}
    (hF : ∀ i, (∫ x, normGradSqFun (g i) (f i) x ∂(μ i)[|U i]) ≤ F)
    (hW : ∀ i, (∫ x, normGradSqFun (g i) (fun y => h i y - f i y) x ∂(μ i)[|U i]) ≤ W i)
    (hε : ∀ i x, x ∈ U i → |h i x - f i x| ≤ ε i)
    {l : Filter ι} (hWlim : Tendsto W l (𝓝 0)) (hεlim : Tendsto ε l (𝓝 0)) :
    ∀ τ : ℝ, 0 < τ → ∀ᶠ i in l, ∀ x ∈ U i,
      |(h i x + (∫ y, squaredDistanceDefect (g i) (h i) y
        ∂(μ i)[|U i]) / 4) -
        (f i x + (∫ y, squaredDistanceDefect (g i) (f i) y
          ∂(μ i)[|U i]) / 4)| < τ := by
  have hcoef : Tendsto (fun i => 3 * F + 2 * W i) l (𝓝 (3 * F)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := 3 * F)).add (hWlim.const_mul 2)
  have hK : Tendsto (fun i => 2 * (3 * F + 2 * W i) * W i) l (𝓝 0) := by
    simpa only [mul_zero] using (hcoef.const_mul 2).mul hWlim
  have hsqrt : Tendsto (fun i => Real.sqrt (2 * (3 * F + 2 * W i) * W i)) l (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hK
    change Tendsto (fun i => Real.sqrt (2 * (3 * F + 2 * W i) * W i)) l (𝓝 (Real.sqrt 0)) at hs
    simpa only [Real.sqrt_zero] using hs
  have hlim : Tendsto (fun i => 2 * ε i + Real.sqrt (2 * (3 * F + 2 * W i) * W i) / 4)
      l (𝓝 0) := by
    simpa only [mul_zero, zero_div, add_zero] using (hεlim.const_mul 2).add (hsqrt.div_const 4)
  intro τ hτ
  filter_upwards [hlim.eventually (Iio_mem_nhds hτ)] with i hi
  intro x hx
  exact (meanSquaredDistanceDefect_normalization_sub_le (g i) (hU i) (hU0 i) (hUfin i)
    (hf i) (hh i) (hfscalar i) (hfi i) (hwi i) (hF i) (hW i) (hε i) x hx).trans_lt hi

end RicciFlow.Analysis.Estimates

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.VariableScaleHeat
import RicciFlow.VolumeDichotomy.LocalSignCanonical

/-! # Heat moments and gradient error in scalar-rescaled pole coordinates -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A four-dimensional rescaled coordinate is exactly a constant multiple of
the centered canonical heat function at physical time s/Q. -/
theorem rescaled_centered_eq_heat (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {Q : ℝ} (hQ : 0 < Q) (x y : M) (s : ℝ) :
    localSignCenteredPotential hn Q (f x) s y = Q / Real.sqrt (Q * f x) *
      (scalarCanonicalHeat hn (s / Q) y - f x) := by
  rw [localSign_centered_value hn hQ, hdim]
  unfold scalarCanonicalHeat
  push_cast
  field_simp
  ring

/-- Exact parabolic cancellation in the squared gradient defect of the rescaled field. -/
theorem rescaled_centered_gradient_eq (hn : normalizedGradientRicciSoliton g f)
    {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q) (x y : M) (hf : 0 < f x) :
    normGradSqFun (localSignScaledMetric hn Q hQ s) (localSignCenteredPotential hn Q (f x) s) y =
      (scalarCanonicalPotential hn (s / Q) y - (1 - s / Q) ^ 2 *
        scalarCanonicalScalar hn (s / Q) y) / f x := by
  rw [localSign_centered_gradient_sq hn hQ hs hf]
  unfold localSignScaledMetric scalarCanonicalScalar
  rw [metricScalarAt_scaleMetric]
  field_simp [hQ.ne', hf.ne']

/-- Slice-by-slice second moment in rescaled time. The leading bound uses
scaled elapsed time |s| even if the pole curvature Q goes to infinity. -/
theorem rescaled_centered_second_moment (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {Q s : ℝ} (hQ : 0 < Q) (x : M) (hf : 0 < f x)
    (μ : Measure M) (h : ScalarHeatSlice hn μ x (s / Q)) :
    Integrable (fun y => (localSignCenteredPotential hn Q (f x) s y) ^ 2) μ ∧
    (∫ y, (localSignCenteredPotential hn Q (f x) s y) ^ 2 ∂μ) ≤
      2 * |s| * (1 + 2 * |s / Q| / f x) := by
  let coef :=  Q / Real.sqrt (Q * f x)
  let U := fun y => scalarCanonicalHeat hn (s / Q) y - f x
  have he (y : M) : (localSignCenteredPotential hn Q (f x) s y) ^ 2 = coef ^ 2 * (U y)^2 := by
    rw [rescaled_centered_eq_heat hn hdim hQ, mul_pow]
  simp_rw [he]
  refine ⟨h.square_integrable.const_mul _, ?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left h.variance (sq_nonneg coef)).trans_eq
  dsimp only [coef]
  rw [div_pow, Real.sq_sqrt (mul_pos hQ hf).le, abs_div, abs_of_pos hQ]
  field_simp [hQ.ne', hf.ne']

/-- A bound uniform over the whole physical time window. There is no
almost-staticity assumption on the scalar-normalized rows in this estimate. -/
theorem rescaled_centered_gradient_defect (hn : normalizedGradientRicciSoliton g f)
    {Q s B : ℝ} (hQ : 0 < Q) (hs : s < 0) (hB : |s / Q| ≤ B)
    (x : M) (hf : 0 < f x) (μ : Measure M) [IsProbabilityMeasure μ]
    (h : ScalarHeatSlice hn μ x (s / Q))
    (hi : Integrable (scalarCanonicalScalar hn (s / Q)) μ)
    (hS : (∫ y, scalarCanonicalScalar hn (s / Q) y ∂μ) ≤ metricScalarAt g x) :
    (∫ y, |normGradSqFun (localSignScaledMetric hn Q hQ s)
      (localSignCenteredPotential hn Q (f x) s) y - 1| ∂μ) ≤
      (Real.sqrt (2 * B * (f x + 2 * B)) + 2 * B + (1 + B)^2 * metricScalarAt g x) / f x := by
  have ht := div_neg_of_neg_of_pos hs hQ
  have hB₀ := (abs_nonneg _).trans hB
  have hvar := h.variance
  have hvar' : (∫ y, (scalarCanonicalHeat hn (s / Q) y - f x)^2 ∂μ) ≤
      2 * B * (f x + 2 * B) := hvar.trans (mul_le_mul (by linarith)
        (by linarith) (by positivity) (by positivity))
  have hFi : Integrable (scalarCanonicalPotential hn (s / Q)) μ := by
    convert h.heat_integrable.sub (integrable_const (2 * (s / Q))) using 1
    ext y
    change _ = scalarCanonicalPotential hn (s / Q) y + _ - _
    ring
  simp_rw [rescaled_centered_gradient_eq hn hQ (hs.trans hQ) x _ hf]
  exact (heat_coordinate_mean_and_defect μ _ _ hf hB₀ (abs_le.mp hB).1 ht.le hFi hi
    (scalarCanonicalScalar_nonneg hn (ht.trans zero_lt_one)) h.mean h.square_integrable
    hvar' hS).2

/-- The uniform gradient-error majorant tends to zero along every sequence
with f→∞ and S/f→0. -/
theorem rescaled_kernel_defect_envelope_zero {B : ℝ} (hB : 0 ≤ B) {F S : ℕ → ℝ}
    (hF : Tendsto F atTop atTop)
    (hr : Tendsto (fun n => S n / F n) atTop (𝓝 0)) :
    Tendsto (fun n => (Real.sqrt (2 * B * (F n + 2 * B)) + 2 * B +
      (1 + B)^2 * S n) / F n) atTop (𝓝 0) := by
  have hplain : Tendsto (fun n => (Real.sqrt (2 * B * (F n + 2 * B)) + 2 * B) / F n)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨A,hA,hbound⟩ := heat_defect_envelope_eventually_small hB (half_pos hε)
    filter_upwards [hF.eventually_ge_atTop A] with n hn
    have h := hbound (F n) hn 0 (by norm_num)
    rw [mul_zero, add_zero] at h
    have hnpos := hA.trans_le hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤
      (Real.sqrt (2 * B * (F n + 2 * B)) + 2 * B) / F n)]
    exact h.trans_lt (half_lt_self hε)
  have hsum := hplain.add (hr.const_mul ((1 + B)^2))
  simpa only [mul_zero, add_zero, ← mul_div_assoc, ← add_div] using hsum

end RicciFlow.VolumeDichotomy

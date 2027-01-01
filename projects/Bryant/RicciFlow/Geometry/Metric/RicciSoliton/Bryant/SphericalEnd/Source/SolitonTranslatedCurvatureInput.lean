/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedQuadratic
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import RicciFlow.Geometry.Curvature.Bounds.RicciNorm
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-! # The central speed and Ricci inequalities from normalized steady physical curvature -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SteadyTranslation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Recover true unscaled scalar and quadratic Ricci bounds from just the
zeroth curvature norm of the length-dilated metric at a point. -/
theorem original_trace_bounds_of_scaled_curvature (g : SmoothRiemannianMetric I M)
    {d C : ℝ} (hd : 0 < d) (x : M)
    (hRm : curvDerivNorm 0 (scaleMetric (d ^ 2) (sq_pos_of_pos hd) g) x ≤ C) :
    |metricScalarAt g x| ≤ d ^ 2 * ((Module.finrank ℝ E : ℝ) ^ 2 * C) ∧
      ∀ v : TangentSpace I x, |ricciTensor g x v v| ≤
        ((Module.finrank ℝ E : ℝ) * C * d ^ 2) * g.inner x v v := by
  let G := scaleMetric (d ^ 2) (sq_pos_of_pos hd) g
  have h0 : 0 ≤ curvDerivNorm 0 G x := Real.sqrt_nonneg _
  constructor
  · have h := (abs_scalar_le_curvDerivNorm G x).trans
      (mul_le_mul_of_nonneg_left hRm (sq_nonneg _))
    change |metricScalarAt (scaleMetric (d ^ 2) (sq_pos_of_pos hd) g) x| ≤ _ at h
    rw [metricScalarAt_scaleMetric,abs_mul,abs_of_pos (inv_pos.mpr (sq_pos_of_pos hd))] at h
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg d)
    rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hd.ne'), one_mul] at h'
  · intro v
    have h := abs_ricciTensor_le_pred_mul_rmNorm G x v
    rw [← curvDerivNorm_zero_eq_sqrt_normSq] at h
    have hl : ((Module.finrank ℝ E : ℝ)-1) * curvDerivNorm 0 G x ≤
        (Module.finrank ℝ E : ℝ) * C :=
      (mul_le_mul_of_nonneg_right (by linarith) h0).trans
        (mul_le_mul_of_nonneg_left hRm (Nat.cast_nonneg _))
    have h' := h.trans (mul_le_mul_of_nonneg_right hl (metric_inner_self_nonneg G x v))
    simpa only [G, ricciTensor_scaleMetric, scaleMetric_inner, mul_assoc] using h'

/-- Unit axial speed, with no sign assumption on scalar curvature. The energy
identity and a uniform bound for the rescaled curvature of the marks suffice. -/
theorem calibrated_central_unit_speed (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    {α : ℝ} (hα : 0 < α) {N : Type*} (i : ℕ → N → M) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    (hzero : Tendsto d atTop (𝓝 0)) (C : ℝ)
    (hRm : ∀ᶠ n in atTop, ∀ z, curvDerivNorm 0 (scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) g)
      (i n z) ≤ C)
    (hE : ∀ x, metricScalarAt g x + g.inner x (gradFun g f x) (gradFun g f x) = α ^ 2) :
    ∀ L : ℝ, 1 < L → ∀ᶠ n in atTop, ∀ z,
      let X := gradFun g f (i n z)
      1 ≤ L * (g.inner (i n z) X X / α ^ 2) ∧ (g.inner (i n z) X X / α ^ 2) ≤ L := by
  intro L hL
  have hL₀ := zero_lt_one.trans hL
  have h1 : 0 < 1 - 1/L := sub_pos.mpr ((div_lt_one hL₀).mpr hL)
  have hm : Tendsto (fun n => (d n) ^ 2 * ((Module.finrank ℝ E : ℝ) ^ 2 * C) / α ^ 2)
      atTop (𝓝 0) := by
    simpa using ((hzero.pow 2).mul_const ((Module.finrank ℝ E : ℝ) ^ 2 * C)).div_const (α ^ 2)
  filter_upwards [hRm, hm.eventually_lt_const (lt_min h1 (sub_pos.mpr hL))] with n hn hsmall
  intro z
  obtain ⟨h, _⟩ := original_trace_bounds_of_scaled_curvature g (hd n) (i n z) (hn z)
  have hh := (div_le_div_of_nonneg_right h (sq_nonneg α)).trans hsmall.le
  rw [← abs_of_pos (sq_pos_of_pos hα), ← abs_div] at hh
  have ha := abs_le.mp hh
  let V := g.inner (i n z) (gradFun g f (i n z)) (gradFun g f (i n z))
  have he : metricScalarAt g (i n z) / α ^ 2 + V / α ^ 2 = 1 := by
    rw [← add_div]
    change (metricScalarAt g (i n z) + _) / α ^ 2 = 1
    rw [hE, div_self (pow_ne_zero 2 hα.ne')]
  have hl : 1/L ≤ V / α ^ 2 := by
    linarith [ha.2.trans (min_le_left _ _)]
  change 1 ≤ L * (V / α ^ 2) ∧ V / α ^ 2 ≤ L
  refine ⟨?_,?_⟩
  · exact (div_le_iff₀ hL₀).mp hl |>.trans_eq (mul_comm _ _)
  · linarith [le_trans (neg_le_neg (min_le_right _ _)) ha.1]

/-- Unit Hamilton normalization of the calibrated speed estimate. -/
theorem central_unit_speed_of_scaled_curvature (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    {N : Type*} (i : ℕ → N → M) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    (hzero : Tendsto d atTop (𝓝 0)) (C : ℝ)
    (hRm : ∀ᶠ n in atTop, ∀ z, curvDerivNorm 0 (scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) g)
      (i n z) ≤ C)
    (hE : ∀ x, metricScalarAt g x + g.inner x (gradFun g f x) (gradFun g f x) = 1) :
    ∀ L : ℝ, 1 < L → ∀ᶠ n in atTop, ∀ z,
      let X := gradFun g f (i n z)
      1 ≤ L * g.inner (i n z) X X ∧ g.inner (i n z) X X ≤ L := by
  simpa only [one_pow, div_one] using calibrated_central_unit_speed g f (α := 1) one_pos i d hd
    hzero C hRm (by simpa only [one_pow] using hE)

end BryantBlueprint.SteadyTranslation

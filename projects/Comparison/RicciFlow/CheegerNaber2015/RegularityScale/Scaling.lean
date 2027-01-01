/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Manifold
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling

/-! # Metric homotheties and the fixed unit cap in Definition 1.6 -/

noncomputable section
open Set Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem riemannCurvatureNorm_scaleMetric (g : SmoothRiemannianMetric I M)
    (a : ℝ) (ha : 0 < a) (x : M) :
    riemannCurvatureNorm (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g) x =
      (a⁻¹) ^ 2 * riemannCurvatureNorm g x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact Geometry.Tensor.sqrt_normSq0S_iterCov_metricRm04_scaleMetric_sq g a ha 0 x

private theorem scaled_threshold (g : SmoothRiemannianMetric I M)
    (a : ℝ) (ha : 0 < a) (x : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (har : a * r ≤ 1) :
    a * r ≤ regularityScale (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g) x ↔
      r ≤ regularityScale g x := by
  rw [le_regularityScale_iff _ _ (mul_pos ha hr), le_regularityScale_iff _ _ hr]
  simp only [hr1, har, true_and]
  have hB := riemannianBallOf_scaleMetric (a ^ 2) (sq_pos_of_pos ha) g x r
  rw [Real.sqrt_sq ha.le] at hB
  rw [hB]
  refine forall_congr' fun y => imp_congr_right fun _ => ?_
  rw [riemannCurvatureNorm_scaleMetric g a ha y, le_div_iff₀ (sq_pos_of_pos (mul_pos ha hr)),
    le_div_iff₀ (sq_pos_of_pos hr)]
  field_simp [ha.ne']

/-- Simultaneously accounting for the unit caps before and after the homothety. -/
theorem min_regularityScale_scaleMetric (g : SmoothRiemannianMetric I M)
    (a : ℝ) (ha : 0 < a) (x : M) :
    min a (regularityScale (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g) x) =
      min 1 (a * regularityScale g x) := by
  let s := regularityScale g x
  let t := regularityScale (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g) x
  have hs1 : s ≤ 1 := regularityScale_le_one g x
  have ht1 : t ≤ 1 := regularityScale_le_one _ x
  have hiff (u : ℝ) (hu : 0 < u) : u ≤ min a t ↔ u ≤ min 1 (a * s) := by
    rw [le_min_iff, le_min_iff]
    constructor
    · rintro ⟨hua, hut⟩
      have hr1 : u / a ≤ 1 := (div_le_one ha).mpr hua
      have he : a * (u / a) = u := by field_simp
      have h := (scaled_threshold g a ha x (div_pos hu ha) hr1
        (by simpa only [he] using hut.trans ht1)).mp (by simpa only [he] using hut)
      exact ⟨hut.trans ht1, by nlinarith [(div_le_iff₀ ha).mp h]⟩
    · rintro ⟨hu1, hus⟩
      have hua := hus.trans ((mul_le_mul_of_nonneg_left hs1 ha.le).trans_eq (mul_one a))
      have hr1 : u / a ≤ 1 := (div_le_one ha).mpr hua
      have he : a * (u / a) = u := by field_simp
      refine ⟨hua, ?_⟩
      conv_lhs => rw [← he]
      apply (scaled_threshold g a ha x (div_pos hu ha) hr1 (by rwa [he])).mpr
      exact (div_le_iff₀ ha).mpr ((mul_comm a s) ▸ hus)
  apply le_antisymm
  · by_cases h : 0 < min a t
    · exact (hiff _ h).mp le_rfl
    · exact (le_of_not_gt h).trans
        (le_min zero_le_one (mul_nonneg ha.le (regularityScale_nonneg _ _)))
  · by_cases h : 0 < min 1 (a * s)
    · exact (hiff _ h).mpr le_rfl
    · exact (le_of_not_gt h).trans (le_min ha.le (regularityScale_nonneg _ _))

theorem regularityScale_scaleMetric_of_one_le (g : SmoothRiemannianMetric I M)
    (a : ℝ) (ha : 1 ≤ a) (x : M) :
    regularityScale (scaleMetric (a ^ 2) (sq_pos_of_pos (zero_lt_one.trans_le ha)) g) x =
      min 1 (a * regularityScale g x) := by
  simpa only [min_eq_right ((regularityScale_le_one _ _).trans ha)] using
    min_regularityScale_scaleMetric g a (zero_lt_one.trans_le ha) x

end DifferentialGeometry

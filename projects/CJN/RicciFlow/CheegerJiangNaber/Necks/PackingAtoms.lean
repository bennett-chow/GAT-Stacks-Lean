/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.PositivePackingMass
import RicciFlow.CheegerJiangNaber.Necks.CoordinateBallSeparation
import RicciFlow.CheegerJiangNaber.Necks.RadiusControl
import RicciFlow.CheegerJiangNaber.Necks.PackingMeasurability

/-! Exact atom masses and isolation of positive-radius neck centers. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A positive-radius center has exactly its prescribed atom mass. The
zero-radius Hausdorff part contributes nothing at that point, also for k=0. -/
theorem neckPackingMeasure_singleton_of_positive (k : ℕ) {C : Set X}
    (r : C → ℝ≥0) (x : C) (hx : 0 < r x) :
    neckPackingMeasure k C r {(x : X)} = (r x : ℝ≥0∞) ^ k := by
  classical
  have hnot : (x : X) ∉ zeroRadiusCenters C r :=
    positiveRadiusCenter_not_mem_zeroRadiusCenters ⟨x, hx⟩
  have he : {(x : X)} ∩ zeroRadiusCenters C r = ∅ :=
    disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr hnot)
  rw [neckPackingMeasure, Measure.add_apply, Measure.sum_apply _ (measurableSet_singleton _),
    Measure.restrict_apply (measurableSet_singleton _), he, measure_empty, add_zero]
  rw [tsum_eq_single (⟨x, hx⟩ : PositiveRadiusCenter C r)]
  · simp
  · intro y hy
    have hval : (y.1 : X) ≠ (x : X) := by
      intro hh
      exact hy (Subtype.ext (Subtype.ext hh))
    simp [hval]

namespace NeckGeometry
variable [ProperSpace X] {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- A positive-radius center is isolated among all centers. Radius
Lipschitz control first excludes zero-radius centers nearby; actual neck
separation then excludes every different positive-radius center. -/
theorem exists_ball_inter_centers_eq_singleton (N : NeckGeometry n k δ η p)
    (x : N.centers) (hx : 0 < N.radius x) :
    ∃ t : ℝ, 0 < t ∧ ball (x : X) t ∩ N.centers = {(x : X)} := by
  have hxR : 0 < (N.radius x : ℝ) := by exact_mod_cast hx
  have hτ : 0 < (neckTau n : ℝ) := by exact_mod_cast neckTau_pos n
  let t := min ((neckTau n : ℝ) ^ 2 * N.radius x) ((N.radius x : ℝ) / ((δ : ℝ) + 1))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  refine ⟨t, ht, ?_⟩
  apply Set.ext
  intro z
  constructor
  · rintro ⟨hz, hzC⟩
    let y : N.centers := ⟨z, hzC⟩
    have hd : dist (x : X) z < t := by simpa only [mem_ball, dist_comm] using hz
    have hdist : ((δ : ℝ) + 1) * dist (x : X) z < N.radius x := by
      have hdiv := hd.trans_le (min_le_right _ _)
      simpa only [mul_comm] using
        (lt_div_iff₀ (by positivity : 0 < (δ : ℝ) + 1)).mp hdiv
    have hh := N.radius_le_add_mul_dist y x
    rw [dist_comm (y : X) (x : X)] at hh
    have hy : 0 < N.radius y := by
      have hz0 : 0 ≤ dist (x : X) z := dist_nonneg
      have hyR : 0 < (N.radius y : ℝ) := by
        change _ ≤ _ + (δ : ℝ) * dist (x : X) z at hh
        nlinarith
      exact_mod_cast hyR
    by_cases hxy : x = y
    · exact mem_singleton_iff.mpr (congrArg Subtype.val hxy).symm
    · have hsep := N.scaled_radius_le_dist_of_positive_center x ⟨y, hy⟩ hxy
      have hsmall := hd.trans_le (min_le_left _ _)
      exact False.elim (not_lt_of_ge hsep hsmall)
  · intro hz
    have hz' : z = (x : X) := mem_singleton_iff.mp hz
    subst z
    exact ⟨mem_ball_self ht, x.property⟩

/-- Every positive-radius center has an open neighborhood of finite actual
packing mass, without assuming S3 or a global positive radius floor. -/
theorem exists_ball_packingMeasure_lt_top_of_positive (N : NeckGeometry n k δ η p)
    (x : N.centers) (hx : 0 < N.radius x) :
    ∃ t : ℝ, 0 < t ∧ neckPackingMeasure k N.centers N.radius (ball (x : X) t) < ⊤ := by
  obtain ⟨t, ht, he⟩ := N.exists_ball_inter_centers_eq_singleton x hx
  refine ⟨t, ht, ?_⟩
  rw [← measure_inter_conull N.packingMeasure_compl_centers, he,
    neckPackingMeasure_singleton_of_positive k N.radius x hx]
  exact ENNReal.pow_lt_top (by simp)

end NeckGeometry
end CheegerJiangNaber

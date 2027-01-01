/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.Geometry
import RicciFlow.Geometry.Metric.SeparatedNets
import RicciFlow.MeasureTheory.Geometry.EuclideanSeparatedPacking

/-! Coarse Euclidean coordinates and finite covers from actual neck axes.
The selected metric coordinates preserve distance up to the displayed axis
thickness and GH distortion. They do not identify the original harmonic map.
The cardinal and covering bounds require separation larger than that error;
they do not provide the fine-scale packing improvement. -/

noncomputable section
open Set Metric WithLp
open scoped NNReal ENNReal
namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- Every admissible neck scale has bounded Euclidean coordinates on its
center set with additive distortion controlled by the actual axis witness.
These are chosen metric coordinates, not the original harmonic coordinates. -/
theorem NeckGeometry.exists_axis_coordinates
    (N : NeckGeometry n k δ η p) (x : N.centers) (r : ℝ≥0)
    (hr : 0 < r) (hrad : N.radius x ≤ r) (hrδ : r ≤ δ⁻¹)
    (hinside : ball (x : X) (2 * (r : ℝ)) ⊆ ball p 2) :
    ∃ f : ↥(N.centers ∩ ball (x : X) (r : ℝ)) → EuclideanSpace ℝ (Fin k),
      (∀ y, ‖f y‖ < r) ∧
      ∀ y z, |dist (f y) (f z) - dist (y : X) (z : X)| ≤
        2 * ((neckTau n : ℝ) + (δ : ℝ) ^ 2) * r := by
  classical
  obtain ⟨w, hw⟩ := N.symmetric x r hr hrad hrδ
  have hnear (y : ↥(N.centers ∩ ball (x : X) (r : ℝ))) :
      ∃ a : ball (SplitCone.vertex : SplitCone k w.link) (r : ℝ),
        (a : SplitCone k w.link).snd = EuclideanCone.vertex ∧
        dist (y : X) (w.approximation a : X) < (neckTau n : ℝ) * r := by
    have hy := N.centers_near_axis x r hr hrad hinside y.property
    rw [← hw, mem_thickening_iff] at hy
    obtain ⟨q, hq, hdist⟩ := hy
    obtain ⟨a, ha, rfl⟩ := hq
    exact ⟨a, ha, hdist⟩
  choose a ha hclose using hnear
  let f := fun y => (a y : SplitCone k w.link).fst
  refine ⟨f, ?_, ?_⟩
  · intro y
    have hnorm := WithLp.dist_fst_le (a y : SplitCone k w.link) SplitCone.vertex
    have hnorm' : ‖f y‖ ≤ dist (a y : SplitCone k w.link) SplitCone.vertex := by
      simpa only [SplitCone.vertex, toLp_fst, dist_zero_right] using hnorm
    exact hnorm'.trans_lt (a y).property
  · intro y z
    have hmodel : dist (a y : SplitCone k w.link) (a z : SplitCone k w.link) =
        dist (f y) (f z) := by
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      rw [prod_dist_sq_eq_of_L2, ha y, ha z, dist_self, zero_pow (by decide : 2 ≠ 0), add_zero]
    have hd := abs_le.mp (w.distortion (a y) (a z))
    change -(2 * (δ : ℝ) ^ 2 * r) ≤
        dist (w.approximation (a y) : X) (w.approximation (a z) : X) -
          dist (a y : SplitCone k w.link) (a z : SplitCone k w.link) ∧
      dist (w.approximation (a y) : X) (w.approximation (a z) : X) -
          dist (a y : SplitCone k w.link) (a z : SplitCone k w.link) ≤
        2 * (δ : ℝ) ^ 2 * r at hd
    rw [hmodel] at hd
    have hy := hclose y
    have hz := hclose z
    have ht1 := dist_triangle4 (y : X) (w.approximation (a y)) (w.approximation (a z)) (z : X)
    have ht2 := dist_triangle4 (w.approximation (a y) : X) y z (w.approximation (a z))
    rw [dist_comm (w.approximation (a z) : X) (z : X)] at ht1
    rw [dist_comm (w.approximation (a y) : X) (y : X)] at ht2
    apply abs_le.mpr
    constructor <;> nlinarith only [hd.1, hd.2, hy, hz, ht1, ht2]
end CheegerJiangNaber

namespace CheegerJiangNaber.NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- Actual center separation exceeding axis thickness yields a rank-k
cardinality bound at every admissible neck scale. -/
theorem card_le_of_axis_separation
    (N : NeckGeometry n k δ η p) (x : N.centers) (r : ℝ≥0)
    (hr : 0 < r) (hrad : N.radius x ≤ r) (hrδ : r ≤ δ⁻¹)
    (hinside : ball (x : X) (2 * (r : ℝ)) ⊆ ball p 2)
    (s : Finset X) (hsub : (s : Set X) ⊆ N.centers ∩ ball (x : X) (r : ℝ))
    {α : ℝ} (hα : 2 * ((neckTau n : ℝ) + (δ : ℝ) ^ 2) < α)
    (hsep : (s : Set X).Pairwise fun y z => α * r ≤ dist y z) :
    (s.card : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 2 / (α - 2 * ((neckTau n : ℝ) + (δ : ℝ) ^ 2))) ^ k) := by
  classical
  obtain ⟨f, hf, hd⟩ := N.exists_axis_coordinates x r hr hrad hrδ hinside
  let g : s → EuclideanSpace ℝ (Fin k) := fun y => f ⟨y, hsub y.property⟩
  let e := 2 * ((neckTau n : ℝ) + (δ : ℝ) ^ 2)
  let t := (α - e) * (r : ℝ) / 2
  have hr' : 0 < (r : ℝ) := hr
  have ht : 0 < t := div_pos (mul_pos (sub_pos.mpr hα) hr') (by norm_num)
  have hg (y : s) : ‖g y‖ < r := hf _
  have hgs : Pairwise fun y z : s => 2 * t ≤ dist (g y) (g z) := by
    intro y z hyz
    have hyz' : (y : X) ≠ (z : X) := fun h => hyz (Subtype.ext h)
    have hsz := hsep y.property z.property hyz'
    have hdist := (abs_le.mp (hd ⟨y, hsub y.property⟩ ⟨z, hsub z.property⟩)).1
    change -(e * (r : ℝ)) ≤ dist (g y) (g z) - dist (y : X) (z : X) at hdist
    dsimp only [t]
    linarith
  have hcard := EuclideanSpace.card_le_of_separated_bounded g hr' ht hg hgs
  have heq : ((r : ℝ) + t) / t = 1 + 2 / (α - e) := by
    dsimp only [t]
    have ha : α - e ≠ 0 := (sub_pos.mpr hα).ne'
    field_simp [ha, hr'.ne']
    ring
  simpa only [Fintype.card_coe, heq, e] using hcard

/-- A neck center ball has an internal finite cover with a rank-k bound
whenever the relative covering radius exceeds the axis error. -/
theorem exists_finset_axis_cover
    (N : NeckGeometry n k δ η p) (x : N.centers) (r : ℝ≥0)
    (hr : 0 < r) (hrad : N.radius x ≤ r) (hrδ : r ≤ δ⁻¹)
    (hinside : ball (x : X) (2 * (r : ℝ)) ⊆ ball p 2)
    {α : ℝ} (hα : 2 * ((neckTau n : ℝ) + (δ : ℝ) ^ 2) < α) :
    ∃ s : Finset X, (s : Set X) ⊆ N.centers ∩ ball (x : X) (r : ℝ) ∧
      IsSeparated (Real.toNNReal (α * r)) (s : Set X) ∧
      IsCover (Real.toNNReal (α * r)) (N.centers ∩ ball (x : X) (r : ℝ)) (s : Set X) ∧
      (s.card : ℝ≥0∞) ≤
        ENNReal.ofReal ((1 + 2 / (α - 2 * ((neckTau n : ℝ) + (δ : ℝ) ^ 2))) ^ k) := by
  have hα0 : 0 < α := lt_of_le_of_lt (by positivity) hα
  have hr' : 0 < (r : ℝ) := hr
  have hscale : 0 < α * (r : ℝ) := mul_pos hα0 hr'
  have hbounded : TotallyBounded (N.centers ∩ ball (x : X) (r : ℝ)) :=
    (isCompact_closedBall (x : X) (r : ℝ)).totallyBounded.subset
      (inter_subset_right.trans ball_subset_closedBall)
  obtain ⟨s, hs, hsep, hcover⟩ := hbounded.exists_finset_isSeparated_isCover
    (Real.toNNReal_pos.mpr hscale).ne'
  refine ⟨s, hs, hsep, hcover, N.card_le_of_axis_separation x r hr hrad hrδ hinside
    s hs hα ?_⟩
  intro y hy z hz hyz
  have hd := hsep hy hz hyz
  change (Real.toNNReal (α * r) : ℝ≥0∞) < edist y z at hd
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hscale.le, edist_dist] at hd
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hscale.le).mp hd).le
end CheegerJiangNaber.NeckGeometry

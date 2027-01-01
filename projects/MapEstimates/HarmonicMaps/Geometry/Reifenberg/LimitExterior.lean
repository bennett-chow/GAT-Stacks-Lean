/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitMap

/-!
# Exact exterior of the actual limit image

The actual cutoff supports lie strictly inside the radius-three-halves ball.
A seed point outside that ball is fixed at every stage. The global displacement
bound prevents the remaining seed points from reaching the exterior of the
radius-two ball. Thus pointwise exterior identity gives an exact image-set
identity, including the radius-two boundary.
-/
open Set Metric Filter
open scoped NNReal Topology
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

private theorem limitMap_eq_self_of_three_halves_le_norm
    (x : L 0 ((c 0 + 2) / 2)) (hx : (3 / 2 : ℝ) ≤ ‖(x : E)‖) :
    d.limitMap hF x = (x : E) := by
  have hcut (n : ℕ) : d.cutoff n (x : E) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h := d.cutoff_support n hmem
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq] at h
    obtain ⟨a, ⟨ha, _hca⟩, hxa⟩ := h
    have hpow : (1 / 1000 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hd : dist (x : E) a ≤ 4 * (2 * (1 / 1000 : ℝ) ^ n / 1000) := hxa
    have ha0 : dist a 0 < 1 := ha
    have ht := dist_triangle (x : E) a 0
    rw [dist_zero_right] at ht
    linarith
  have hfinite (n : ℕ) : d.finiteMap hF n x = (x : E) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change d.squash hF n (d.finiteMap hF n x) = (x : E)
      rw [ih]
      exact d.squash_eq_self_of_cutoff_eq_zero hF n (hcut n)
  have hlim : Tendsto (fun n => d.finiteMap hF n x) atTop (𝓝 (x : E)) :=
    tendsto_const_nhds.congr fun n => (hfinite n).symm
  exact hlim.limUnder_eq

/-- The exterior of the actual limit image agrees exactly with the exterior
of its affine seed, including points of norm exactly two. -/
theorem range_limitMap_diff_ball_two
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) :
    range (d.limitMap hF) \ ball (0 : E) 2 =
      (L 0 ((c 0 + 2) / 2) : Set E) \ ball (0 : E) 2 := by
  apply Subset.antisymm
  · rintro z ⟨⟨x, rfl⟩, hz⟩
    have hx : (3 / 2 : ℝ) ≤ ‖(x : E)‖ := by
      by_contra hnot
      have hxn : ‖(x : E)‖ < (3 / 2 : ℝ) := lt_of_not_ge hnot
      have hzn : 2 ≤ ‖d.limitMap hF x‖ := by
        simpa only [mem_ball, dist_zero_right, not_lt] using hz
      have he : ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) ≤ 1 / 100000 := by
        exact_mod_cast hsmall
      have hd : dist (x : E) (d.limitMap hF x) ≤ (1 / 4 : ℝ) := by
        calc
          _ ≤ 2 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) / (1 - (1 / 1000 : ℝ)) := by
            simpa only [finiteMap, id_eq, pow_zero, mul_one] using
              d.dist_finiteMap_limitMap_le hF hsmall 0 x
          _ ≤ 1 / 4 := by
            apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 1000)).mpr
            linarith
      have ht := dist_triangle (d.limitMap hF x) (x : E) 0
      rw [dist_comm (d.limitMap hF x) (x : E), dist_zero_right, dist_zero_right] at ht
      linarith
    have heq := d.limitMap_eq_self_of_three_halves_le_norm hF x hx
    exact ⟨by rw [heq]; exact x.property, hz⟩
  · rintro z ⟨hz, hzb⟩
    refine ⟨⟨⟨z, hz⟩, d.limitMap_eq_self_of_two_le_norm hF ⟨z, hz⟩ ?_⟩, hzb⟩
    simpa only [mem_ball, dist_zero_right, not_lt] using hzb

end Reifenberg.CutoffData

/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.StoppingApproximation
import HarmonicMaps.Topology.MetricSpace.HausdorffScaling
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic

/-!
# Same-family bilateral approximation in the physical annular window

The actual strict-radius and below-cutoff estimates give this physical
application.
Both sides use the same open physical ball. The reference plane is transported
from the original assigned family; no graph or family is replaced.
Source: Chow--Jiang--Naber, working v59 Chapter9
`e:annular_decomp:physical_bilateral_approximation`.
-/

open Set Metric
open scoped NNReal ENNReal
noncomputable section

private theorem fourfold_image_inter_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a z : E) (s : ℝ) (S : Set E) :
    (fun y => a + (4 : ℝ) • y) '' (S ∩ ball z s) =
      ((fun y => a + (4 : ℝ) • y) '' S) ∩ ball (a + (4 : ℝ) • z) (4 * s) := by
  have hd (y : E) : dist (a + (4 : ℝ) • y) (a + (4 : ℝ) • z) =
      4 * dist y z := by
    rw [dist_add_left, dist_smul₀]
    norm_num
  ext y
  constructor
  · rintro ⟨p, ⟨hp, hpb⟩, rfl⟩
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rw [mem_ball, hd]
    exact mul_lt_mul_of_pos_left hpb (by norm_num)
  · rintro ⟨⟨p, hp, rfl⟩, hpb⟩
    refine ⟨p, ⟨hp, ?_⟩, rfl⟩
    rw [mem_ball, hd] at hpb
    change dist p z < s
    linarith only [hpb]

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (D : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

private theorem exists_strict_reference_for_small_ball
    {z : E} (hz : z ∈ range (D.limitMap hF) ∩ ball (0 : E) 1)
    {s : ℝ} (hs : 0 < s) (hs2 : s < 2) (hcs : c z / 100 ≤ s)
    (hbudget : (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) ≤ 1 / 1000) :
    ∃ q : ℝ, c z < q ∧ q < 2 ∧
      hausdorffEDist (range (D.limitMap hF) ∩ ball z s)
        ((L z q : Set E) ∩ ball z s) ≤
          ENNReal.ofReal (404 * (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) * s) := by
  let K : ℝ := 33000 * (graphBound M₁ M₂ : ℝ) + 4
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hδs : 0 ≤ K * (δ : ℝ) * s := by positivity
  by_cases hsc : s ≤ c z
  · have hc : 0 < c z := hs.trans_le hsc
    let q := min ((101 / 100 : ℝ) * c z) ((c z + 2) / 2)
    have hc2 := (hF.cutoff_bounds z hz.2).2
    have hcq : c z < q := lt_min (by linarith) (by linarith)
    have hq2 : q < 2 := (min_le_right _ _).trans_lt (by linarith)
    exact ⟨q, hcq, hq2,
      D.hausdorffEDist_range_limitMap_inter_ball_le_below_cutoff hF hz hc hbudget s hcs hsc⟩
  · have hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000 := by
      apply NNReal.coe_le_coe.mp
      change (graphBound M₁ M₂ : ℝ) * (δ : ℝ) ≤ 1 / 100000
      nlinarith only [hbudget, δ.coe_nonneg]
    refine ⟨s, lt_of_not_ge hsc, hs2, ?_⟩
    apply (D.hausdorffEDist_range_limitMap_inter_ball_le hF hsmall hz
      (lt_of_not_ge hsc) hs2).trans
    apply ENNReal.ofReal_le_ofReal
    change K * (δ : ℝ) * s ≤ 404 * K * (δ : ℝ) * s
    nlinarith only [hδs]

/-- The actual fourfold range has a genuine k-plane approximation throughout
c_phys(x)/100 ≤ r ≤ 4, including both endpoints, at every positive radius.
The right-hand side retains the exact existing cutoff-budget coefficient. -/
theorem range_fourfold_limitMap_exists_approximating_plane
    (a x : E) (hxball : x ∈ ball a 4)
    (hxrange : x ∈ range (fun p => a + (4 : ℝ) • D.limitMap hF p))
    {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 4)
    (hcr : 4 * c ((1 / 4 : ℝ) • (x - a)) / 100 ≤ r)
    (hbudget : (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) ≤ 1 / 1000) :
    ∃ Q : AffineSubspace ℝ E, Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
      hausdorffEDist
        (range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball x r)
        ((Q : Set E) ∩ ball x r) ≤
          ENNReal.ofReal (404 * (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) * r) := by
  let z := (1 / 4 : ℝ) • (x - a)
  let s := r / 4
  let f : E →ᵃ[ℝ] E := (AffineEquiv.constVAdd ℝ E a).toAffineMap.comp
    (AffineMap.homothety (0 : E) 4)
  have hf (y : E) : f y = a + (4 : ℝ) • y := by
    simp [f, AffineMap.homothety_apply]
  have hzx : a + (4 : ℝ) • z = x := by
    simp only [z, smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul]
    abel
  have hsr : 4 * s = r := by dsimp only [s]; ring
  have hzball : z ∈ ball (0 : E) 1 := by
    have hh : ‖x - a‖ < 4 := by simpa only [mem_ball, dist_eq_norm] using hxball
    rw [mem_ball_zero_iff]
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    linarith only [hh]
  have hzrange : z ∈ range (D.limitMap hF) := by
    obtain ⟨p, hp⟩ := hxrange
    refine ⟨p, ?_⟩
    dsimp only [z]
    rw [← hp, add_sub_cancel_left, smul_smul]
    norm_num
  have hs : 0 < s := by dsimp only [s]; positivity
  have hs2 : s < 2 := by dsimp only [s]; linarith only [hr4]
  have hcs : c z / 100 ≤ s := by change 4 * c z / 100 ≤ r at hcr; dsimp only [s]; linarith
  obtain ⟨q, hcq, hq2, happrox⟩ :=
    D.exists_strict_reference_for_small_ball hF ⟨hzrange, hzball⟩ hs hs2 hcs hbudget
  have hq : 0 < q := (hF.cutoff_bounds z hzball).1.trans_lt hcq
  have hdim := (hF.dimension z hzball q hq hcq.le hq2.le).2
  have hdir : ((L z q).map f).direction = (L z q).direction := by
    rw [AffineSubspace.map_direction]
    have hlin : f.linear = (4 : ℝ) • LinearMap.id := by
      ext y
      simp [f, AffineMap.homothety_linear]
    rw [hlin, Submodule.map_smul _ _ _ (by norm_num), Submodule.map_id]
  obtain ⟨p, hp, _⟩ := hF.intersects z hzball q hq hcq.le hq2.le
  have hdim' : Module.finrank ℝ ((L z q).map f).direction = k := by
    rw [hdir]
    exact hdim
  refine ⟨(L z q).map f, ⟨⟨f p, ⟨p, hp, rfl⟩⟩⟩, hdim', ?_⟩
  have hplane : (((L z q).map f : AffineSubspace ℝ E) : Set E) =
      (fun y => a + (4 : ℝ) • y) '' (L z q : Set E) := by
    change f '' (L z q : Set E) = _
    congr 1
    exact funext hf
  have hrange : range (fun p => a + (4 : ℝ) • D.limitMap hF p) =
      (fun y => a + (4 : ℝ) • y) '' range (D.limitMap hF) := by
    exact range_comp' (fun y => a + (4 : ℝ) • y) (D.limitMap hF)
  rw [hrange, hplane, ← hzx, ← hsr,
    ← fourfold_image_inter_ball a z s (range (D.limitMap hF)),
    ← fourfold_image_inter_ball a z s (L z q : Set E)]
  have hedist (y w : E) : edist (a + (4 : ℝ) • y) (a + (4 : ℝ) • w) =
      ((4 : ℝ≥0) : ℝ≥0∞) * edist y w := by
    rw [edist_dist, edist_dist, dist_add_left, dist_smul₀]
    norm_num only [Real.norm_ofNat]
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [Metric.hausdorffEDist_image_of_edist_eq_mul
    (fun y => a + (4 : ℝ) • y) (K := 4) (by norm_num) hedist]
  apply (mul_le_mul_right happrox (4 : ℝ≥0∞)).trans_eq
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end Reifenberg.CutoffData

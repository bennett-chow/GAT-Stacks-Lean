/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitLowerMass
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Near-sharp lower volume of the actual stopped image

Actual stopped, finite-stage and full-seed patches cover a near-full projected
ball. The continuous coverage lemma is applied to strict interior test disks;
no recentered construction or global-to-local degree assumption is used.
Rank zero and nonpositive proposed radii are explicit. The weighted linear
coefficient follows from Bernoulli's inequality with its positive part.
Source: Chow--Jiang--Naber, working revision2026-10-26-v74, Chapter6,
`c:Reifenberg_subspace_volume`, lower-bound proof.
-/

open Set Metric EuclideanGeometry
open scoped NNReal ENNReal
noncomputable section

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The actual coarse-stage chart covers a near-full projected ball. A
nonpositive conclusion radius makes this coverage empty, with no new smallness
hypothesis. The eventual mass theorem must treat rank zero separately. -/
private theorem nearSharp_projection_coverage_of_coarse_stage
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ)
    {x : E} (hx : x ∈ ball (0 : E) 1) (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r)
    (hct : c x ≤ 2 * (1 / 1000 : ℝ) ^ n)
    (hcoarse : 4 * r ≤ 2 * (1 / 1000 : ℝ) ^ n)
    (hupper : 2 * (1 / 1000 : ℝ) ^ n ≤ 100000 * r) :
    ∃ P : Submodule ℝ E, Module.finrank ℝ P = k ∧
      ball (0 : P) ((1 - 1000000 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ)) * r) ⊆
        (fun y : E => P.orthogonalProjectionOnto (y - x)) ''
          (range (d.limitMap hF) ∩ ball x r) := by
  classical
  let t : ℝ := 2 * (1 / 1000 : ℝ) ^ n
  have ht : 0 < t := by dsimp [t]; positivity
  have hscale : partitionScale d.cutoff n x = t :=
    d.scale_eq_of_cutoff_eq_one n (d.cutoff_core n x hx hct).eq_of_nhds
  let Q := extendedPlane c L (partitionScale d.cutoff n) x t
  let P := Q.direction
  let : NormedSpace ℝ P := P.normedSpace
  let : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
  let : Nonempty Q := hF.extendedPlane_nonempty (d.original_center hF n) ht hscale.le
  have hpos (z : E) : 0 < partitionScale d.cutoff n z :=
    lt_of_lt_of_le ht
      ((d.scale_properties hF.cutoff_lipschitz
        (fun w hw => (hF.cutoff_bounds w hw).2) n).2.1 z).1
  have hdim : Module.finrank ℝ P = k :=
    (hF.extendedPlane_dimension hpos (d.original_center hF n) hscale.le).2
  let q : E := orthogonalProjection Q x
  let e : ℝ := (graphBound M₁ M₂ * δ : ℝ≥0)
  have he0 : 0 ≤ e := NNReal.coe_nonneg _
  have he : e ≤ 1 / 100000 := by exact_mod_cast hsmall
  have he1 : e ≤ 1 := he.trans (by norm_num)
  let τ : ℝ := e * t / (1 - (1 / 1000 : ℝ))
  have hτ0 : 0 ≤ τ := by dsimp [τ]; positivity
  have hτr : τ ≤ 101000 * e * r := by
    have hmul := mul_le_mul_of_nonneg_left hupper he0
    change e * t ≤ e * (100000 * r) at hmul
    dsimp only [τ]
    apply (div_le_iff₀ (by norm_num : 0 < 1 - (1 / 1000 : ℝ))).mpr
    nlinarith only [hmul, mul_nonneg he0 hr.le]
  have hτt : τ < t / 3 := by
    have hmul := mul_le_mul_of_nonneg_right he ht.le
    dsimp only [τ]
    apply (div_lt_iff₀ (by norm_num : 0 < 1 - (1 / 1000 : ℝ))).mpr
    nlinarith
  let S := L 0 ((c 0 + 2) / 2)
  let fn : S → E := fun a => d.finiteMap hF n a
  have htail (a : S) : dist (fn a) (d.limitMap hF a) ≤ τ := by
    convert d.dist_finiteMap_limitMap_le hF hsmall n a using 1
    dsimp [fn, τ, e, t]
    ring
  obtain ⟨u, hu, hinc, hclip, hbounds⟩ :=
    d.finiteImage_exists_normal_graph hF hsmall n hx hct
  let U : Set P := ball 0 (t / 2)
  let G : P → E := fun v => q + (v : E) + (u v : E)
  have huLip : LipschitzOnWith (graphBound M₁ M₂ * δ) u U :=
    (convex_ball (0 : P) (t / 2)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun v hv => (hu.contDiffAt (isOpen_ball.mem_nhds hv)).differentiableAt
        (by norm_num))
      (fun v hv => NNReal.coe_le_coe.mp (hbounds v hv).2.1)
  have hGLip : LipschitzOnWith (1 + graphBound M₁ M₂ * δ) G U :=
    P.lipschitzOnWith_normalGraph q huLip
  have hGdist (v w : P) (hv : v ∈ U) (hw : w ∈ U) :
      dist (G v) (G w) ≤ (1 + e) * dist v w := by
    simpa only [NNReal.coe_add, NNReal.coe_one] using hGLip.dist_le_mul v hv w hw
  obtain ⟨a, ha⟩ := hxrange
  have han : fn a ∈ d.finiteImage hF n ∩ ball x (t / 3) := by
    refine ⟨mem_image_of_mem (d.finiteMap hF n) a.property, ?_⟩
    change dist (fn a) x < t / 3
    rw [← ha]
    exact (htail a).trans_lt hτt
  rw [hclip] at han
  obtain ⟨v₀, hv₀, hv₀n⟩ := han.1
  change G v₀ = fn a at hv₀n
  have hv₀τ : ‖v₀‖ ≤ τ := by
    have hh := Q.norm_tangent_le_dist_graph_point x v₀ (u v₀)
    change ‖v₀‖ ≤ dist (G v₀) x at hh
    rw [hv₀n] at hh
    exact hh.trans (by simpa only [ha] using htail a)
  let s : ℝ := (r - (3 + e) * τ) / (1 + e)
  let ρ : ℝ := (1 - 1000000 * e) * r
  have hden : 0 < 1 + e := by positivity
  have hs : s ≤ r := by
    dsimp only [s]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_nonneg he0 hr.le,
      mul_nonneg (show 0 ≤ 3 + e by positivity) hτ0]
  have hρ : ρ ≤ s - τ := by
    have heτ : e * τ ≤ τ := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr he1) hτ0]
    have herror : (4 + 2 * e) * τ ≤ 606000 * e * r := by
      nlinarith only [heτ, hτr]
    have hproduct : (1 + e) * ρ ≤ r - 999999 * e * r := by
      dsimp only [ρ]
      nlinarith only [mul_nonneg (sq_nonneg e) hr.le]
    apply (le_sub_iff_add_le).mpr
    change ρ + τ ≤ (r - (3 + e) * τ) / (1 + e)
    apply (le_div_iff₀ hden).mpr
    nlinarith only [herror, hproduct, mul_nonneg he0 hr.le]
  refine ⟨P, hdim, ?_⟩
  intro y hy
  have hyn : ‖y‖ < ρ := by simpa only [mem_ball, dist_zero_right] using hy
  have hys : ‖y‖ + τ < s := by linarith only [hyn, hρ]
  let R : ℝ := (‖y‖ + τ + s) / 2
  have hRlo : ‖y‖ + τ < R := by dsimp only [R]; linarith only [hys]
  have hRs : R < s := by dsimp only [R]; linarith only [hys]
  have hR : 0 < R := by linarith only [hRlo, norm_nonneg y, hτ0]
  have hRr : R < r := hRs.trans_le hs
  have hC (v : closedBall (0 : P) R) : (v : P) ∈ U := by
    have hv : ‖(v : P)‖ ≤ R := by
      simpa only [mem_closedBall, dist_zero_right] using v.property
    change dist (v : P) 0 < t / 2
    rw [dist_zero_right]
    change 4 * r ≤ t at hcoarse
    linarith only [hv, hRr, hcoarse, hr]
  have hGRange (v : closedBall (0 : P) R) : G v ∈ range fn := by
    obtain ⟨b, hb, hbn⟩ := hinc ⟨v, hC v, rfl⟩
    exact ⟨⟨b, hb⟩, hbn⟩
  let Gn : closedBall (0 : P) R → range fn := fun v => ⟨G v, hGRange v⟩
  have hGc : Continuous (fun v : closedBall (0 : P) R => G v) := by
    have huc : Continuous (fun v : closedBall (0 : P) R => u v) :=
      hu.continuousOn.comp_continuous continuous_subtype_val hC
    exact (continuous_const.add
      (P.subtypeL.continuous.comp continuous_subtype_val)).add
        (Pᗮ.subtypeL.continuous.comp huc)
  have hGn : Continuous Gn := hGc.subtype_mk _
  let en : S ≃ₜ range fn :=
    (d.finiteMap_isClosedEmbedding_seed hF hsmall n).isEmbedding.toHomeomorph
  let lift : closedBall (0 : P) R → S := fun v => en.symm (Gn v)
  have hlift : Continuous lift := en.symm.continuous.comp hGn
  have hfnlift (v : closedBall (0 : P) R) : fn (lift v) = G v := by
    exact congrArg (fun z : range fn => (z : E)) (en.apply_symm_apply (Gn v))
  let H : closedBall (0 : P) R → E := fun v => d.limitMap hF (lift v)
  have hH : Continuous H := (d.limitMap_continuous hF hsmall).comp hlift
  have hHG (v : closedBall (0 : P) R) : dist (H v) (G v) ≤ τ := by
    rw [← hfnlift v, dist_comm]
    exact htail (lift v)
  have hHball (v : closedBall (0 : P) R) : H v ∈ ball x r := by
    have hv : ‖(v : P)‖ ≤ R := by
      simpa only [mem_closedBall, dist_zero_right] using v.property
    have hvdist : dist (v : P) v₀ ≤ R + τ := by
      calc
        dist (v : P) v₀ ≤ dist (v : P) 0 + dist (0 : P) v₀ := dist_triangle _ _ _
        _ = ‖(v : P)‖ + ‖v₀‖ := by rw [dist_zero_right, dist_zero_left]
        _ ≤ R + τ := add_le_add hv hv₀τ
    have hnx : dist (G v₀) x ≤ τ := by rw [hv₀n, ← ha]; exact htail a
    have hdist : dist (H v) x ≤ (1 + e) * R + (3 + e) * τ := by
      calc
        dist (H v) x ≤ dist (H v) (G v) + dist (G v) x := dist_triangle _ _ _
        _ ≤ τ + (dist (G v) (G v₀) + dist (G v₀) x) :=
          add_le_add (hHG v) (dist_triangle _ _ _)
        _ ≤ τ + ((1 + e) * (R + τ) + τ) :=
          add_le_add (le_refl τ) (add_le_add
            ((hGdist v v₀ (hC v) hv₀).trans
              (mul_le_mul_of_nonneg_left hvdist hden.le)) hnx)
        _ = (1 + e) * R + (3 + e) * τ := by ring
    have hstrict : (1 + e) * R + (3 + e) * τ < r := by
      have hh := (lt_div_iff₀ hden).mp hRs
      change R * (1 + e) < r - (3 + e) * τ at hh
      linarith only [hh]
    exact hdist.trans_lt hstrict
  let f : closedBall (0 : P) R → P :=
    fun v => P.orthogonalProjectionOnto (H v - x)
  have hf : Continuous f :=
    P.orthogonalProjectionOnto.continuous.comp (hH.sub continuous_const)
  have hclose (v : closedBall (0 : P) R) : dist (f v) (v : P) ≤ τ := by
    have hcoord : P.orthogonalProjectionOnto (G v - x) = (v : P) :=
      Q.orthogonalProjectionOnto_graph_point_sub_base x v (u v)
    rw [← hcoord]
    have hh := P.lipschitzWith_orthogonalProjectionOnto.dist_le_mul (H v - x) (G v - x)
    have hh' : dist (f v) (P.orthogonalProjectionOnto (G v - x)) ≤
        dist (H v) (G v) := by
      simpa only [f, NNReal.coe_one, one_mul, dist_eq_norm,
        sub_sub_sub_cancel_right] using hh
    exact hh'.trans (hHG v)
  have hcover := Metric.ball_subset_range_of_continuous_dist_le hR f hf hclose
  have hy' : y ∈ ball (0 : P) (R - τ) := by
    rw [mem_ball, dist_zero_right]
    linarith only [hRlo]
  obtain ⟨v, hv⟩ := hcover hy'
  exact ⟨H v, ⟨mem_range_self (lift v), hHball v⟩, hv⟩

/-- The coarse stage is produced from actual cutoff and radius data. This
includes the transition c(x)/100 < r < c(x), not only the active r≥c(x) case. -/
private theorem nearSharp_projection_coverage_of_small_radius
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    {x : E} (hx : x ∈ ball (0 : E) 1) (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r) (hrsmall : r < 1 / 2) (hcut : c x < 100 * r) :
    ∃ P : Submodule ℝ E, Module.finrank ℝ P = k ∧
      ball (0 : P) ((1 - 1000000 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ)) * r) ⊆
        (fun y : E => P.orthogonalProjectionOnto (y - x)) ''
          (range (d.limitMap hF) ∩ ball x r) := by
  let b : ℝ := max (4 * r) (c x)
  have hb : 0 < b := (show 0 < 4 * r by positivity).trans_le (le_max_left _ _)
  have hb2 : b ≤ 2 := max_le (by linarith) (hF.cutoff_bounds x hx).2.le
  obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near_of_lt_one
    (show 0 < b / 2 by positivity) (show b / 2 ≤ 1 by linarith)
    (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num : (1 / 1000 : ℝ) < 1)
  have hbt : b ≤ 2 * (1 / 1000 : ℝ) ^ n := by linarith only [hnhi]
  have htb : 2 * (1 / 1000 : ℝ) ^ n ≤ 1000 * b := by
    rw [pow_succ] at hnlo
    linarith only [hnlo]
  have hbr : b < 100 * r := max_lt (by linarith) hcut
  apply d.nearSharp_projection_coverage_of_coarse_stage hF hsmall n hx hxrange hr
  · exact (le_max_right _ _).trans hbt
  · exact (le_max_left _ _).trans hbt
  · exact htb.trans (by linarith only [hbr])

end Reifenberg.CutoffData
end


open Set Metric EuclideanGeometry MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- At large radii the full affine seed, not a clipped stage-zero graph disk,
supplies the continuous near-identity patch. -/
private theorem nearSharp_projection_coverage_of_large_radius
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    {x : E} (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hrlarge : 1 / 2 ≤ r) :
    ∃ P : Submodule ℝ E, Module.finrank ℝ P = k ∧
      ball (0 : P) ((1 - 1000000 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ)) * r) ⊆
        (fun y : E => P.orthogonalProjectionOnto (y - x)) ''
          (range (d.limitMap hF) ∩ ball x r) := by
  classical
  let Q := L 0 ((c 0 + 2) / 2)
  let P := Q.direction
  let : NormedSpace ℝ P := P.normedSpace
  let : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
  obtain ⟨hsone, hcs, hstwo, hsmeet⟩ := hF.seed_scale_properties
  let : Nonempty Q := (hsmeet.mono inter_subset_left).to_subtype
  have hdim : Module.finrank ℝ P = k :=
    (hF.dimension 0 (mem_ball_self (by norm_num)) _
      ((by norm_num : (0 : ℝ) < 1).trans_le hsone) hcs.le hstwo.le).2
  let q : E := orthogonalProjection Q x
  let e : ℝ := (graphBound M₁ M₂ * δ : ℝ≥0)
  have he0 : 0 ≤ e := NNReal.coe_nonneg _
  let τ : ℝ := 2 * e / (1 - (1 / 1000 : ℝ))
  have hτ0 : 0 ≤ τ := by dsimp [τ]; positivity
  have hτ : τ ≤ 3 * e := by
    dsimp only [τ]
    apply (div_le_iff₀ (by norm_num : 0 < 1 - (1 / 1000 : ℝ))).mpr
    nlinarith only [he0]
  have htail (a : Q) : dist (a : E) (d.limitMap hF a) ≤ τ := by
    simpa only [finiteMap, id_eq, pow_zero, mul_one] using
      d.dist_finiteMap_limitMap_le hF hsmall 0 a
  obtain ⟨a, ha⟩ := hxrange
  have hoff : dist q x ≤ τ := by
    rw [dist_comm, dist_orthogonalProjection_eq_infDist]
    apply (infDist_le_dist_of_mem a.property).trans
    rw [← ha, dist_comm]
    exact htail a
  let seed : P → Q := fun v => ⟨q + (v : E), by
    rw [add_comm]
    exact Q.vadd_mem_of_mem_direction v.property (orthogonalProjection_mem x)⟩
  have hseed : Continuous seed := by
    exact (continuous_const.add P.subtypeL.continuous).subtype_mk _
  let ρ : ℝ := (1 - 1000000 * e) * r
  have hρ : ρ ≤ r - 3 * τ := by
    have her := mul_le_mul_of_nonneg_left hrlarge he0
    dsimp only [ρ]
    nlinarith only [hτ, her, he0]
  refine ⟨P, hdim, ?_⟩
  intro y hy
  have hyn : ‖y‖ < ρ := by simpa only [mem_ball, dist_zero_right] using hy
  have hys : ‖y‖ + τ < r - 2 * τ := by linarith only [hyn, hρ]
  let R : ℝ := (‖y‖ + τ + (r - 2 * τ)) / 2
  have hRlo : ‖y‖ + τ < R := by dsimp only [R]; linarith only [hys]
  have hRhi : R < r - 2 * τ := by dsimp only [R]; linarith only [hys]
  have hR : 0 < R := by linarith only [hRlo, hτ0, norm_nonneg y]
  let H : closedBall (0 : P) R → E := fun v => d.limitMap hF (seed v)
  have hH : Continuous H :=
    (d.limitMap_continuous hF hsmall).comp (hseed.comp continuous_subtype_val)
  have hHG (v : closedBall (0 : P) R) : dist (H v) (q + (v : P)) ≤ τ := by
    rw [dist_comm]
    exact htail (seed v)
  have hHball (v : closedBall (0 : P) R) : H v ∈ ball x r := by
    have hv : ‖(v : P)‖ ≤ R := by
      simpa only [mem_closedBall, dist_zero_right] using v.property
    have hGq : dist (q + (v : P)) q = ‖(v : P)‖ := by
      simp only [dist_eq_norm, add_sub_cancel_left, Submodule.norm_coe]
    have hb : dist (H v) x ≤ R + 2 * τ := by
      calc
        dist (H v) x ≤ dist (H v) (q + (v : P)) + dist (q + (v : P)) x :=
          dist_triangle _ _ _
        _ ≤ τ + (dist (q + (v : P)) q + dist q x) :=
          add_le_add (hHG v) (dist_triangle _ _ _)
        _ ≤ τ + (R + τ) := by rw [hGq]; exact add_le_add le_rfl (add_le_add hv hoff)
        _ = R + 2 * τ := by ring
    exact hb.trans_lt (by linarith only [hRhi])
  let f : closedBall (0 : P) R → P :=
    fun v => P.orthogonalProjectionOnto (H v - x)
  have hf : Continuous f :=
    P.orthogonalProjectionOnto.continuous.comp (hH.sub continuous_const)
  have hclose (v : closedBall (0 : P) R) : dist (f v) (v : P) ≤ τ := by
    have hcoord : P.orthogonalProjectionOnto (q + (v : P) - x) = (v : P) := by
      simpa only [Submodule.coe_zero, add_zero] using
        Q.orthogonalProjectionOnto_graph_point_sub_base x (v : P) (0 : Pᗮ)
    rw [← hcoord]
    have hh := P.lipschitzWith_orthogonalProjectionOnto.dist_le_mul
      (H v - x) (q + (v : P) - x)
    have hh' : dist (f v) (P.orthogonalProjectionOnto (q + (v : P) - x)) ≤
        dist (H v) (q + (v : P)) := by
      simpa only [f, NNReal.coe_one, one_mul, dist_eq_norm,
        sub_sub_sub_cancel_right] using hh
    exact hh'.trans (hHG v)
  have hcover := Metric.ball_subset_range_of_continuous_dist_le hR f hf hclose
  have hy' : y ∈ ball (0 : P) (R - τ) := by
    rw [mem_ball, dist_zero_right]
    linarith only [hRlo]
  obtain ⟨v, hv⟩ := hcover hy'
  exact ⟨H v, ⟨mem_range_self (seed v), hHball v⟩, hv⟩

/-- The actual stopping graph retains its small slope. Canonical coordinates
force its zero-parameter point to be the prescribed actual carrier center. -/
private theorem nearSharp_projection_coverage_of_stopped_radius
    {x : E} (hx : x ∈ ball (0 : E) 1) (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r) (hcr : r ≤ c x / 100) :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    B₂ * δ ≤ 1 / 100000 →
      ∃ P : Submodule ℝ E, Module.finrank ℝ P = k ∧
        ball (0 : P) ((1 - 200 * (B₂ : ℝ) * δ) * r) ⊆
          (fun y : E => P.orthogonalProjectionOnto (y - x)) ''
            (range (d.limitMap hF) ∩ ball x r) := by
  classical
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₁ := F B₀
  let B₂ := F B₁
  dsimp only
  intro hreg
  have hc : 0 < c x := by linarith only [hr, hcr]
  let ρ : ℝ := c x / 100
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let σ : ℝ := min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2)
  have hc2 := (hF.cutoff_bounds x hx).2
  have hcσ : c x < σ := lt_min (by linarith) (by linarith)
  have hσ2 : σ < 2 := (min_le_right _ _).trans_lt (by linarith)
  let Q := L x σ
  let P := Q.direction
  let : NormedSpace ℝ P := P.normedSpace
  let : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
  let : Nonempty Q := by
    obtain ⟨z, hz, _⟩ := hF.intersects x hx σ (hc.trans hcσ) hcσ.le hσ2.le
    exact ⟨⟨z, hz⟩⟩
  have hdim : Module.finrank ℝ P = k :=
    (hF.dimension x hx σ (hc.trans hcσ) hcσ.le hσ2.le).2
  let q : E := orthogonalProjection Q x
  obtain ⟨g, _hg, hinc, _hclip, hcenter, hgLip⟩ :=
    d.range_limitMap_exists_lipschitz_graph_at_positive_cutoff hF hx hxrange hc hreg
  let U : Set P := ball 0 ρ
  let G : P → E := fun v => q + (v : E) + (g v : E)
  let slope : ℝ≥0 := 200 * B₂ * δ
  have hslope : (slope : ℝ) = 200 * (B₂ : ℝ) * δ := by
    simp only [slope, NNReal.coe_mul, NNReal.coe_ofNat]
  have hzero : (0 : P) ∈ U := mem_ball_self hρ
  change G 0 = x at hcenter
  change LipschitzOnWith slope g U at hgLip
  have hGLip : LipschitzOnWith (1 + slope) G U := P.lipschitzOnWith_normalGraph q hgLip
  refine ⟨P, hdim, ?_⟩
  intro v hv
  have hn : ‖v‖ < (1 - (slope : ℝ)) * r := by
    simpa only [mem_ball, dist_zero_right, hslope] using hv
  have hvr : (1 - (slope : ℝ)) * r ≤ r := by
    nlinarith only [mul_nonneg slope.coe_nonneg hr.le]
  have hvU : v ∈ U := by
    change dist v 0 < ρ
    rw [dist_zero_right]
    exact hn.trans_le (hvr.trans hcr)
  have hdist : dist (G v) x < r := by
    have hh := hGLip.dist_le_mul v hvU 0 hzero
    have hh' : dist (G v) x ≤ (1 + (slope : ℝ)) * ‖v‖ := by
      simpa only [hcenter, NNReal.coe_add, NNReal.coe_one, dist_zero_right] using hh
    have hprod : (1 + (slope : ℝ)) * ((1 - (slope : ℝ)) * r) ≤ r := by
      nlinarith only [mul_nonneg (sq_nonneg (slope : ℝ)) hr.le]
    exact hh'.trans_lt
      ((mul_lt_mul_of_pos_left hn (by positivity : 0 < 1 + (slope : ℝ))).trans_le hprod)
  refine ⟨G v, ⟨hinc ⟨v, hvU, rfl⟩, hdist⟩, ?_⟩
  exact Q.orthogonalProjectionOnto_graph_point_sub_base x v (g v)

/-- All actual radius regimes, with the common explicit linear defect.
This is a private assembly feeding the single public mass conclusion below. -/
private theorem nearSharp_projection_coverage
    {x : E} (hx : x ∈ ball (0 : E) 1) (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r) :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    let C₀ : ℝ := 1000000 * (graphBound M₁ M₂ : ℝ) + 200 * B₂
    B₂ * δ ≤ 1 / 100000 →
      ∃ P : Submodule ℝ E, Module.finrank ℝ P = k ∧
        ball (0 : P) ((1 - C₀ * δ) * r) ⊆
          (fun y : E => P.orthogonalProjectionOnto (y - x)) ''
            (range (d.limitMap hF) ∩ ball x r) := by
  classical
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₁ := F B₀
  let B₂ := F B₁
  let C₀ : ℝ := 1000000 * (graphBound M₁ M₂ : ℝ) + 200 * B₂
  dsimp only
  intro hreg
  have hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right (graphBound_le_two_stopping_steps M₁ M₂)
      (show (0 : ℝ≥0) ≤ δ from bot_le)).trans hreg
  have hA : (1 - C₀ * δ) * r ≤
      (1 - 1000000 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ)) * r := by
    dsimp only [C₀]
    rw [NNReal.coe_mul]
    nlinarith only [mul_nonneg (mul_nonneg B₂.coe_nonneg δ.coe_nonneg) hr.le]
  have hB : (1 - C₀ * δ) * r ≤ (1 - 200 * (B₂ : ℝ) * δ) * r := by
    dsimp only [C₀]
    nlinarith only [mul_nonneg
      (mul_nonneg (graphBound M₁ M₂).coe_nonneg δ.coe_nonneg) hr.le]
  by_cases hstop : r ≤ c x / 100
  · obtain ⟨P, hdim, hcover⟩ :=
      d.nearSharp_projection_coverage_of_stopped_radius hF hx hxrange hr hstop hreg
    exact ⟨P, hdim, (ball_subset_ball hB).trans hcover⟩
  by_cases hsmallr : r < 1 / 2
  · have hcut : c x < 100 * r := by linarith only [not_le.mp hstop]
    obtain ⟨P, hdim, hcover⟩ :=
      d.nearSharp_projection_coverage_of_small_radius hF hsmall hx hxrange hr hsmallr hcut
    exact ⟨P, hdim, (ball_subset_ball hA).trans hcover⟩
  · obtain ⟨P, hdim, hcover⟩ :=
      d.nearSharp_projection_coverage_of_large_radius hF hsmall hxrange (le_of_not_gt hsmallr)
    exact ⟨P, hdim, (ball_subset_ball hA).trans hcover⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- Centered near-sharp spherical lower mass of the SAME actual limit carrier.
The positive part is literal `ofReal`; no extra smallness is needed for a
nonpositive defect radius. Rank zero is included with mass at least one. -/
theorem nearSharp_pow_le_sphericalHausdorffMeasure_limitMap_inter_ball
    {x : E} (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ ball (0 : E) 1) :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    let C₀ : ℝ := 1000000 * (graphBound M₁ M₂ : ℝ) + 200 * B₂
    B₂ * δ ≤ 1 / 100000 →
      ENNReal.ofReal ((1 - C₀ * δ) * r) ^ k ≤
        (Measure.sphericalHausdorffMeasure k : Measure E)
          (range (d.limitMap hF) ∩ ball x r) := by
  classical
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₁ := F B₀
  let B₂ := F B₁
  let C₀ : ℝ := 1000000 * (graphBound M₁ M₂ : ℝ) + 200 * B₂
  dsimp only
  intro hreg
  let ρ : ℝ := (1 - C₀ * δ) * r
  change ENNReal.ofReal ρ ^ k ≤
    (Measure.sphericalHausdorffMeasure k : Measure E)
      (range (d.limitMap hF) ∩ ball x r)
  have hx : x ∈ ball (0 : E) 1 := hball (mem_ball_self hr)
  by_cases hk : k = 0
  · subst k
    have hsingle : (1 : ℝ≥0∞) ≤ (Measure.sphericalHausdorffMeasure 0 : Measure E) {x} := by
      simpa only [Nat.cast_zero, Measure.hausdorffMeasure_zero_singleton,
        pow_zero, one_smul] using
        Measure.hausdorffMeasure_le_two_pow_sphericalHausdorffMeasure (X := E) 0 {x}
    have hsub : ({x} : Set E) ⊆ range (d.limitMap hF) ∩ ball x r :=
      singleton_subset_iff.mpr ⟨hxrange, mem_ball_self hr⟩
    simpa only [pow_zero] using hsingle.trans (measure_mono hsub)
  by_cases hρ : 0 < ρ
  · obtain ⟨P, hdim, hcover⟩ := d.nearSharp_projection_coverage hF hx hxrange hr hreg
    let : Nontrivial P := Module.nontrivial_of_finrank_pos (R := ℝ) (by
      rw [hdim]
      exact Nat.pos_of_ne_zero hk)
    let : Nontrivial E := Function.Injective.nontrivial P.subtype_injective
    let f : E → P := fun y => P.orthogonalProjectionOnto (y - x)
    have hf : LipschitzWith 1 f := by
      apply LipschitzWith.of_dist_le_mul
      intro y z
      have hh := P.lipschitzWith_orthogonalProjectionOnto.dist_le_mul (y - x) (z - x)
      simpa only [f, NNReal.coe_one, one_mul, dist_eq_norm,
        sub_sub_sub_cancel_right] using hh
    simpa only [hdim] using hf.pow_le_sphericalHausdorffMeasure_of_ball_subset_image
      (0 : P) hρ hcover
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hρ), zero_pow hk]
    exact zero_le

end Reifenberg.CutoffData
end


open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

private theorem positivePart_linear_le_power (k : ℕ) (t : ℝ)
    (r : ℝ) :
    ENNReal.ofReal (1 - (k : ℝ) * t) * ENNReal.ofReal r ^ k ≤
      ENNReal.ofReal ((1 - t) * r) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  by_cases ht : t ≤ 1
  · have hBern : 1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
      have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -t) k
      simpa only [mul_neg, sub_eq_add_neg] using h
    rw [ENNReal.ofReal_mul (sub_nonneg.mpr ht), mul_pow]
    apply mul_le_mul' _ le_rfl
    rw [← ENNReal.ofReal_pow (sub_nonneg.mpr ht)]
    exact ENNReal.ofReal_le_ofReal hBern
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have hkt : 1 ≤ (k : ℝ) * t := by nlinarith only [hk1, not_le.mp ht]
    rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hkt), zero_mul]
    exact zero_le

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (d : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The same actual local lower mass with a linear prefactor and the literal
chosen spherical weight. No additional smallness is needed for this inequality;
a positive uniform lower coefficient requires an explicit further bound. -/
theorem smul_sphericalHausdorffMeasure_limitMap_inter_ball_ge_linear
    (ω : ℝ≥0) {x : E} (hxrange : x ∈ range (d.limitMap hF))
    {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ ball (0 : E) 1) :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    let C₀ : ℝ := 1000000 * (graphBound M₁ M₂ : ℝ) + 200 * B₂
    B₂ * δ ≤ 1 / 100000 →
      (ω : ℝ≥0∞) * ENNReal.ofReal (1 - (k : ℝ) * C₀ * δ) *
        ENNReal.ofReal r ^ k ≤
      ((ω : ℝ≥0∞) • (Measure.sphericalHausdorffMeasure k : Measure E))
        (range (d.limitMap hF) ∩ ball x r) := by
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₁ := F B₀
  let B₂ := F B₁
  let C₀ : ℝ := 1000000 * (graphBound M₁ M₂ : ℝ) + 200 * B₂
  dsimp only
  intro hreg
  change (ω : ℝ≥0∞) * ENNReal.ofReal (1 - (k : ℝ) * C₀ * δ) *
      ENNReal.ofReal r ^ k ≤ _
  have hmass := d.nearSharp_pow_le_sphericalHausdorffMeasure_limitMap_inter_ball
    hF hxrange hr hball hreg
  have hlinear := positivePart_linear_le_power k (C₀ * δ) r
  rw [Measure.smul_apply, smul_eq_mul]
  have h := mul_le_mul' (show (ω : ℝ≥0∞) ≤ ω from le_rfl) (hlinear.trans hmass)
  simpa only [mul_assoc] using h

end Reifenberg.CutoffData
end

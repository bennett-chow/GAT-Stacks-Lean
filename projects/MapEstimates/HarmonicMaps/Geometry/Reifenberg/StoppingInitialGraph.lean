/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.StoppingProjection
import HarmonicMaps.Geometry.Reifenberg.StoppingCoherence
import HarmonicMaps.Geometry.Reifenberg.LimitMap
import HarmonicMaps.Geometry.AffineGraphImage
import HarmonicMaps.Analysis.InnerProductSpace.Regraph

/-!
# Initial finite graph over the strict stopping reference

Regraph the actual finite image at the last admissible scale over the strict
original query. One finite graph supplies both its local coherence bounds and
the coarse distance-to-plane estimate obtained from the actual limit trajectory.

Source: Chow--Jiang--Naber, Chapter 6, working revision 2026-10-24-v40,
`p:reifenberg:regularity_target` and `l:reifenberg:stopping_comparisons`.
This is the initial graph for the corrected smaller-radius regularity theorem;
the subsequent actual transitions and limit identification are separate.
-/
open Set Metric EuclideanGeometry ContinuousLinearMap
open scoped NNReal ENNReal ContDiff
noncomputable section

namespace Reifenberg.CutoffData

section Regraph
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  (P Q : Submodule ℝ X) [CompleteSpace P] [CompleteSpace Q]
local instance : NormedSpace ℝ P := P.normedSpace
local instance : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
local instance : NormedSpace ℝ Q := Q.normedSpace
local instance : NormedSpace ℝ Qᗮ := Qᗮ.normedSpace

/-- Numerical specialization of the existing affine inverse construction. -/
private theorem stopping_regraph (a b : X) {u : P → Pᗮ}
    {C e : ℝ≥0} {h : ℝ} (hh : 0 < h)
    (hsmall : (32 * (C + 1)) * e ≤ 1 / 100000)
    (horigin : ‖a - b‖ ≤ 2 * (e : ℝ) * h)
    (hgap : ‖P.starProjection - Q.starProjection‖ ≤ e)
    (hu : ContDiffOn ℝ 2 u (ball (0 : P) (h / 3)))
    (hu0 : ∀ x ∈ ball (0 : P) (h / 3), ‖u x‖ ≤ 2 * (C : ℝ) * e * h)
    (hu1 : ∀ x ∈ ball (0 : P) (h / 3), ‖fderiv ℝ u x‖ ≤ 2 * (C : ℝ) * e)
    (hu2 : ∀ x ∈ ball (0 : P) (h / 3),
      ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 2 * (C : ℝ) * e / h) :
    let U := ball (0 : P) (h / 3)
    let V := ball (0 : Q) (h / 4)
    let J : P → Q := fun x => Q.orthogonalProjectionOnto (a - b + (x : X) + (u x : X))
    ∃ g : Q → Qᗮ, ContDiffOn ℝ 2 g V ∧
      (fun x : P => a + (x : X) + (u x : X)) '' U =
        (fun y : Q => b + (y : X) + (g y : X)) '' (J '' U) ∧
      closedBall (0 : Q) (h / 4) ⊆ J '' U ∧
      ∀ y ∈ V, ‖g y‖ ≤ 32 * ((C : ℝ) + 1) * e * h ∧
        ‖fderiv ℝ g y‖ ≤ 32 * ((C : ℝ) + 1) * e ∧
        ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ 32 * ((C : ℝ) + 1) * e / h := by
  let U := ball (0 : P) (h / 3)
  let V := ball (0 : Q) (h / 4)
  let J : P → Q := fun x => Q.orthogonalProjectionOnto (a - b + (x : X) + (u x : X))
  let f : ℝ≥0 := 2 * C * e
  let k : ℝ≥0 := ⟨2 * (C : ℝ) * e / h, by positivity⟩
  have hf : (f : ℝ) = 2 * (C : ℝ) * e := rfl
  have hk : (k : ℝ) = 2 * (C : ℝ) * e / h := rfl
  have htotal : 32 * ((C : ℝ) + 1) * e ≤ 1 / 100000 := by exact_mod_cast hsmall
  have he64 : (e : ℝ) ≤ 1 / 64 := by nlinarith [mul_nonneg C.coe_nonneg e.coe_nonneg]
  have hf64 : (f : ℝ) ≤ 1 / 64 := by rw [hf]; nlinarith [e.coe_nonneg]
  have helt : e < 1 := by exact_mod_cast (show (e : ℝ) < 1 by linarith)
  have hflt : f < 1 := by exact_mod_cast (show (f : ℝ) < 1 by linarith)
  have hbudget : e * f ≤ f * (1 - e) := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_mul, NNReal.coe_sub helt.le, NNReal.coe_one]
    nlinarith [f.coe_nonneg]
  have hul : LipschitzOnWith f u U :=
    (convex_ball (0 : P) (h / 3)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x hx => (hu.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num))
      (fun x hx => NNReal.coe_le_coe.mp (hu1 x hx))
  obtain ⟨g, hg, himage, _hparam, hheight, hfirst, hsecond, _, hcover⟩ :=
    P.exists_regraph_over_nearby_affine_planes Q a b (δ := e) (ε := f) (κ := k) (c := f)
      isOpen_ball hu hul hu2 hgap helt hflt hbudget
  let K : ℝ≥0 := (1 - f)⁻¹ * (1 - e)⁻¹
  have hK : (K : ℝ) ≤ 2 := by
    have hi (z : ℝ≥0) (hz : (z : ℝ) ≤ 1 / 64) : (1 - (z : ℝ))⁻¹ ≤ 64 / 63 := by
      apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - (z : ℝ))).mpr
      linarith
    have hprod := mul_le_mul (hi f hf64) (hi e he64)
      (inv_nonneg.mpr (by linarith : 0 ≤ 1 - (e : ℝ)))
      (by norm_num : (0 : ℝ) ≤ 64 / 63)
    simp only [K, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub hflt.le,
      NNReal.coe_sub helt.le, NNReal.coe_one]
    exact hprod.trans (by norm_num)
  have hzeroU : (0 : P) ∈ U := mem_ball_self (by positivity)
  have hJ0 : ‖J 0‖ ≤ h / 100000 := by
    calc
      _ ≤ ‖a - b + (u 0 : X)‖ := by
        simpa only [J, ZeroMemClass.coe_zero, add_zero] using
          Q.norm_orthogonalProjectionOnto_apply_le (a - b + (u 0 : X))
      _ ≤ ‖a - b‖ + ‖u 0‖ := norm_add_le _ _
      _ ≤ 2 * (e : ℝ) * h + 2 * (C : ℝ) * e * h := add_le_add horigin (hu0 0 hzeroU)
      _ ≤ h / 100000 := by
        nlinarith [mul_le_mul_of_nonneg_right htotal hh.le,
          mul_nonneg (mul_nonneg C.coe_nonneg e.coe_nonneg) hh.le]
  have hinner : closedBall (0 : P) (7 * h / 24) ⊆ U :=
    closedBall_subset_ball (by linarith)
  have hγ : (63 / 64 : ℝ) ^ 2 ≤ (1 - (f : ℝ)) * (1 - (e : ℝ)) := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have hcovered : closedBall (0 : Q) (h / 4) ⊆ J '' U := by
    intro y hy
    apply hcover 0 (7 * h / 24) (by positivity) hinner
    change dist y (J 0) ≤ (1 - (f : ℝ)) * (1 - (e : ℝ)) * (7 * h / 24)
    have hy' : ‖y‖ ≤ h / 4 := by simpa only [mem_closedBall, dist_zero_right] using hy
    have ht := dist_triangle y 0 (J 0)
    simp only [dist_zero_right, dist_zero_left] at ht
    have hm := mul_le_mul_of_nonneg_right hγ (by positivity : 0 ≤ 7 * h / 24)
    nlinarith
  have hV : V ⊆ J '' U := ball_subset_closedBall.trans hcovered
  refine ⟨g, hg.mono hV, himage, hcovered, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hV hy
  have hxnorm : ‖x‖ ≤ h := by
    have hx' : ‖x‖ < h / 3 := by simpa only [U, mem_ball, dist_zero_right] using hx
    linarith
  have hproj : ‖Qᗮ.orthogonalProjectionOnto (a - b)‖ ≤ 2 * (e : ℝ) * h :=
    (Qᗮ.norm_orthogonalProjectionOnto_apply_le (a - b)).trans horigin
  refine ⟨?_, ?_, ?_⟩
  · apply (hheight x hx).trans
    calc
      _ ≤ 2 * (e : ℝ) * h + (e : ℝ) * h + 2 * (C : ℝ) * e * h := by
        gcongr
        exact hu0 x hx
      _ ≤ _ := by
        nlinarith [mul_nonneg (mul_nonneg C.coe_nonneg e.coe_nonneg) hh.le,
          mul_nonneg e.coe_nonneg hh.le]
  · apply (hfirst x hx).trans
    change ((e : ℝ) + f) * (K : ℝ) ≤ _
    calc
      _ ≤ ((e : ℝ) + f) * 2 := mul_le_mul_of_nonneg_left hK (by positivity)
      _ ≤ _ := by rw [hf]; nlinarith [e.coe_nonneg, mul_nonneg C.coe_nonneg e.coe_nonneg]
  · apply (hsecond x hx).trans
    change ((e : ℝ) + f) * e * k * (K : ℝ) ^ 3 + (k : ℝ) * (K : ℝ) ^ 2 ≤ _
    calc
      _ ≤ 1 * 1 * (k : ℝ) * 2 ^ 3 + (k : ℝ) * 2 ^ 2 := by
        gcongr
        · linarith
        · linarith
      _ = 24 * (C : ℝ) * e / h := by rw [hk]; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hh.le
        nlinarith [e.coe_nonneg, mul_nonneg C.coe_nonneg e.coe_nonneg]
end Regraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

omit [FiniteDimensional ℝ E] in
private theorem initial_reference_nonempty {x : E}
    (hx : x ∈ ball (0 : E) 1) (hc : 0 < c x) :
    Nonempty (L x (min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2))) := by
  have hc2 : c x < 2 := (hF.cutoff_bounds x hx).2
  have hlo : c x < min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2) :=
    lt_min (by linarith) (by linarith)
  have hhi : min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2) < 2 :=
    (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨a, ha, _⟩ := hF.intersects x hx _ (hc.trans hlo) hlo.le hhi.le
  exact ⟨⟨a, ha⟩⟩

/-- The last admissible finite graph is a small local-error graph over the
strict original stopping query. Its coarse origin margin is derived from
membership in the actual limit, using the very same finite graph witness. -/
theorem finiteImage_exists_graph_at_stopping_reference
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (n : ℕ) {x : E} (hx : x ∈ ball (0 : E) 1)
    (hxrange : x ∈ range (d.limitMap hF)) (hc : 0 < c x)
    (hct : c x ≤ 2 * (1 / 1000 : ℝ) ^ n)
    (htc : 2 * (1 / 1000 : ℝ) ^ n < 1000 * c x) :
    let Q := L x (min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2))
    letI : NormedSpace ℝ Q.direction := Q.direction.normedSpace
    letI : NormedSpace ℝ Q.directionᗮ := Q.directionᗮ.normedSpace
    letI : Nonempty Q := initial_reference_nonempty hF hx hc
    let q : Q := orthogonalProjection Q x
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let e := (coherenceError (ball 0 1) c L x (c x) ((10 : ℝ) ^ 13)).toNNReal
    dist (q : E) x ≤ c x / 40 ∧
      ∃ v : Q.direction → Q.directionᗮ, ContDiffOn ℝ 2 v (ball 0 (c x / 4)) ∧
        (fun y : Q.direction => (q : E) + (y : E) + (v y : E)) ''
          ball (0 : Q.direction) (c x / 4) ⊆ d.finiteImage hF n ∧
        d.finiteImage hF n ∩ ball x (c x / 4) =
          (fun y : Q.direction => (q : E) + (y : E) + (v y : E)) ''
            ball (0 : Q.direction) (c x / 4) ∩ ball x (c x / 4) ∧
        ∀ y ∈ ball (0 : Q.direction) (c x / 4),
          ‖v y‖ ≤ ((B₀ * e : ℝ≥0) : ℝ) * c x ∧ ‖fderiv ℝ v y‖ ≤ (B₀ * e : ℝ≥0) ∧
            ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ ((B₀ * e : ℝ≥0) : ℝ) / c x := by
  let t := 2 * (1 / 1000 : ℝ) ^ n
  have ht : 0 < t := by dsimp [t]; positivity
  change c x ≤ t at hct
  change t < 1000 * c x at htc
  let A := graphBound M₁ M₂
  let C := localGraphBound M₁ M₂
  let B : ℝ≥0 := 256 * (1 + 3 * (2000 * M₁ + 4000000 * M₂))
  have hA : (A : ℝ) = 256000 + 256 + 4 * (B : ℝ) := by
    norm_num only [A, graphBound, B, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
  have hC : (C : ℝ) = 128 + (B : ℝ) / 1000 := by
    simp only [C, localGraphBound, B, NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one]
  have hCA : 4 * (C : ℝ) ≤ A := by rw [hC, hA]; nlinarith [B.coe_nonneg]
  have hB0A : 32 * ((C : ℝ) + 1) ≤ A := by
    rw [hC, hA]
    nlinarith [B.coe_nonneg]
  have hAd : (A : ℝ) * δ ≤ 1 / 100000 := by exact_mod_cast hsmall
  have hBδ : 32 * ((C : ℝ) + 1) * δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right hB0A δ.coe_nonneg).trans hAd
  have hδ : (δ : ℝ) ≤ 1 / 16 := by
    rw [hA] at hAd
    nlinarith [mul_nonneg B.coe_nonneg δ.coe_nonneg]
  let e₀ := coherenceError (ball 0 1) c L x (c x) ((10 : ℝ) ^ 13)
  let e : ℝ≥0 := e₀.toNNReal
  have he₀ : e₀ ≤ ENNReal.ofReal (δ : ℝ) := by
    apply (coherenceError_le_iff hc).mpr
    intro y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
    rw [← ENNReal.ofReal_mul δ.coe_nonneg]
    exact hF.coherent x hx (c x) hc le_rfl y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
  have heδ : (e : ℝ) ≤ δ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top he₀
    rwa [ENNReal.toReal_ofReal δ.coe_nonneg] at h
  have hebudget : (32 * (C + 1)) * e ≤ 1 / 100000 := by
    apply NNReal.coe_le_coe.mp
    change 32 * ((C : ℝ) + 1) * e ≤ _
    exact (mul_le_mul_of_nonneg_left heδ (by positivity)).trans hBδ
  let η₀ := coherenceError (ball 0 1) c L x (2 * t) ((10 : ℝ) ^ 7)
  let η : ℝ≥0 := η₀.toNNReal
  have hηδ : (η : ℝ) ≤ 4 * (δ : ℝ) := by
    have hη₀ : η₀ ≤ ENNReal.ofReal (4 * (δ : ℝ)) :=
      hF.coherenceError_le (by linarith) hx (by positivity : 0 < 2 * t)
        (by linarith) (by norm_num : (10 : ℝ) ≤ 10 ^ 7)
        (by norm_num : (10 : ℝ) ^ 7 ≤ 10 ^ 13)
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hη₀
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (δ : ℝ))] at h
  have hηlocal : (η : ℝ) ≤ 2 * (e : ℝ) * c x / t :=
    hF.coherenceError_toReal_le_of_stopping_scale hδ hx hc hct htc.le
  have hηt : (η : ℝ) * t ≤ 2 * (e : ℝ) * c x :=
    (le_div_iff₀ ht).mp hηlocal
  have hηe : (η : ℝ) ≤ 2 * (e : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hct (by positivity : 0 ≤ 2 * (e : ℝ))
    nlinarith
  let P := extendedPlane c L (partitionScale d.cutoff n) x t
  let Q := L x (min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2))
  let : NormedSpace ℝ P.direction := P.direction.normedSpace
  let : NormedSpace ℝ P.directionᗮ := P.directionᗮ.normedSpace
  let : NormedSpace ℝ Q.direction := Q.direction.normedSpace
  let : NormedSpace ℝ Q.directionᗮ := Q.directionᗮ.normedSpace
  have hσ : partitionScale d.cutoff n x = t :=
    d.scale_eq_of_cutoff_eq_one n (d.cutoff_core n x hx hct).eq_of_nhds
  let : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF n) ht hσ.le
  let : Nonempty Q := initial_reference_nonempty hF hx hc
  let p : P := orthogonalProjection P x
  let q : Q := orthogonalProjection Q x
  obtain ⟨u, hu, hinc, hclip, hbounds⟩ :=
    d.finiteImage_exists_normal_graph_with_coherence_bounds hF hsmall n hx hct
  let F : P.direction → E := fun y => (p : E) + (y : E) + (u y : E)
  have hcoarse (y : P.direction) (hy : y ∈ ball (0 : P.direction) (t / 2)) :
      ‖u y‖ ≤ (A : ℝ) * δ * t := by
    apply (hbounds y hy).1.trans
    change (C : ℝ) * η * t ≤ (A : ℝ) * δ * t
    apply mul_le_mul_of_nonneg_right _ ht.le
    calc
      _ ≤ (C : ℝ) * (4 * δ) := mul_le_mul_of_nonneg_left hηδ C.coe_nonneg
      _ ≤ (A : ℝ) * δ := by nlinarith [mul_le_mul_of_nonneg_right hCA δ.coe_nonneg]
  obtain ⟨a, hax⟩ := hxrange
  have htail : dist (d.finiteMap hF n a) x ≤
      (1000 / 999 : ℝ) * ((A : ℝ) * δ * t) := by
    have h := d.dist_finiteMap_limitMap_le hF hsmall n a
    rw [hax] at h
    convert h using 1
    dsimp [A, t]
    ring
  have htailclip : d.finiteMap hF n a ∈ ball x (t / 3) := by
    change dist (d.finiteMap hF n a) x < t / 3
    have hsmallt := mul_le_mul_of_nonneg_right hAd ht.le
    linarith
  have hpoint : d.finiteMap hF n a ∈ F '' ball (0 : P.direction) (t / 2) := by
    have hin : d.finiteMap hF n a ∈ d.finiteImage hF n ∩ ball x (t / 3) :=
      ⟨mem_image_of_mem (d.finiteMap hF n) a.property, htailclip⟩
    rw [hclip] at hin
    exact hin.1
  obtain ⟨y₀, hy₀, hyimage⟩ := hpoint
  have hAdt : (A : ℝ) * δ * t < c x / 100 := by
    have hsmallt := mul_le_mul_of_nonneg_right hAd ht.le
    linarith
  have hpoffset : dist x (p : E) < (201 / 10000 : ℝ) * c x := by
    have h := P.dist_projection_le_dist_graph_point_add x p y₀ (u y₀)
    change dist x (p : E) ≤ dist x (F y₀) + ‖u y₀‖ at h
    rw [hyimage, dist_comm x (d.finiteMap hF n a)] at h
    have hucoarse := hcoarse y₀ hy₀
    nlinarith
  have hproj := d.extendedProjection_bounds_at_stopping_reference hF hδ n
    (x := x) (b := x) (z := x) hx hc (by change c x / 1000 ≤ t; linarith)
    htc.le (by simp only [dist_self]; positivity) hσ.le (mem_ball_self hc)
  have horigin : ‖(p : E) - (q : E)‖ ≤ 2 * (e : ℝ) * c x := hproj.1
  have hgap : ‖P.direction.starProjection - Q.direction.starProjection‖ ≤ e := hproj.2
  have hqoffset : dist (q : E) x ≤ c x / 40 := by
    have h := dist_triangle (q : E) (p : E) x
    rw [dist_comm (p : E) x, dist_eq_norm (q : E) (p : E), norm_sub_rev] at h
    have hsmallh := mul_le_mul_of_nonneg_right hBδ hc.le
    have heh := mul_le_mul_of_nonneg_right heδ hc.le
    nlinarith [mul_nonneg (mul_nonneg C.coe_nonneg δ.coe_nonneg) hc.le]
  let U := ball (0 : P.direction) (c x / 3)
  have hU : U ⊆ ball (0 : P.direction) (t / 2) := ball_subset_ball (by linarith)
  have hu0 (y : P.direction) (hy : y ∈ U) : ‖u y‖ ≤ 2 * (C : ℝ) * e * c x := by
    apply (hbounds y (hU hy)).1.trans
    change (C : ℝ) * η * t ≤ 2 * (C : ℝ) * e * c x
    nlinarith [mul_le_mul_of_nonneg_left hηt C.coe_nonneg]
  have hu1 (y : P.direction) (hy : y ∈ U) : ‖fderiv ℝ u y‖ ≤ 2 * (C : ℝ) * e := by
    apply (hbounds y (hU hy)).2.1.trans
    change (C : ℝ) * η ≤ 2 * (C : ℝ) * e
    nlinarith [mul_le_mul_of_nonneg_left hηe C.coe_nonneg]
  have hu2 (y : P.direction) (hy : y ∈ U) :
      ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ 2 * (C : ℝ) * e / c x := by
    apply (hbounds y (hU hy)).2.2.trans
    change (C : ℝ) * η / t ≤ 2 * (C : ℝ) * e / c x
    apply (div_le_div_iff₀ ht hc).mpr
    have hm := mul_le_mul_of_nonneg_left hηe C.coe_nonneg
    nlinarith [mul_le_mul_of_nonneg_right hm hc.le,
      mul_le_mul_of_nonneg_left hct (by positivity : 0 ≤ 2 * (C : ℝ) * e)]
  obtain ⟨v, hv, himage, hcover, hvbounds⟩ := stopping_regraph P.direction Q.direction
    (p : E) (q : E) (C := C) (e := e) hc hebudget horigin hgap (hu.mono hU) hu0 hu1 hu2
  let J : P.direction → Q.direction := fun y => Q.direction.orthogonalProjectionOnto
    ((p : E) - (q : E) + (y : E) + (u y : E))
  have hold : d.finiteImage hF n ∩ ball x (t / 3) ⊆ range F := by
    rw [hclip]
    exact inter_subset_left.trans (image_subset_range _ _)
  obtain ⟨hnew, hnewclip⟩ := P.graph_image_inter_ball_eq_of_dist_le Q x id u v
    (S := d.finiteImage hF n) (T := J '' U)
    (α := c x / 3) (β := c x / 4) (ρ := c x / 4) (R := t / 3) (d := 0)
    ((image_mono hU).trans hinc) hold (by simpa only [Function.id_comp] using himage)
    (ball_subset_closedBall.trans hcover) (by intro z _; simp)
    (by linarith) (by linarith) le_rfl
  rw [image_id] at hnew hnewclip
  refine ⟨hqoffset, v, hv, hnew, hnewclip, ?_⟩
  simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat, NNReal.coe_one]
    using hvbounds

end Reifenberg.CutoffData

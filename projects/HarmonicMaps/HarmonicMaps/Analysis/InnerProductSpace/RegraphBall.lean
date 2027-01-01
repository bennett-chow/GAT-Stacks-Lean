/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.InnerProductSpace.Regraph

/-!
# Uniform affine regraph bounds on a smaller centered ball

Small origin, plane, height, and derivative errors produce one actual image
graph covering a fixed smaller disk. The same witness retains its exact image
and parameter identities and the uniform height, slope, and curvature bounds.
-/
open Set Metric ContinuousLinearMap
open scoped NNReal ContDiff
noncomputable section
namespace Submodule
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  (P Q : Submodule ℝ X) [CompleteSpace P] [CompleteSpace Q]
local instance : NormedSpace ℝ P := P.normedSpace
local instance : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
local instance : NormedSpace ℝ Q := Q.normedSpace
local instance : NormedSpace ℝ Qᗮ := Qᗮ.normedSpace

/-- First-order regraphing covers the same smaller centered disk and retains
one actual graph. A C² input and second-derivative bound upgrade that same
witness; neither is needed for its height, slope or coverage. -/
theorem exists_regraph_on_smaller_ball_with_fderiv_bound (a b : X) {u : P → Pᗮ}
    {B H₀ G δ : ℝ≥0} {s : ℝ} {n : WithTop ℕ∞} (hs : 0 < s)
    (hsmall : (H₀ + 2 * G + 4 * B) * δ ≤ 1 / 100000)
    (horigin : ‖a - b‖ ≤ ((G * δ : ℝ≥0) : ℝ) * s)
    (hgap : ‖P.starProjection - Q.starProjection‖ ≤ (G * δ : ℝ≥0))
    (hu : ContDiffOn ℝ n u (ball (0 : P) (2 * s / 3))) (hn : 1 ≤ n)
    (hu0 : ∀ x ∈ ball (0 : P) (2 * s / 3), ‖u x‖ ≤ ((H₀ * δ : ℝ≥0) : ℝ) * s)
    (hu1 : ∀ x ∈ ball (0 : P) (2 * s / 3), ‖fderiv ℝ u x‖ ≤ (2 * B * δ : ℝ≥0)) :
    let U := ball (0 : P) (2 * s / 3)
    let V := ball (0 : Q) (s / 2)
    let J : P → Q := fun x => Q.orthogonalProjectionOnto (a - b + (x : X) + (u x : X))
    let A : ℝ≥0 := H₀ + 2 * G + 4 * B
    ∃ g : Q → Qᗮ, ContDiffOn ℝ n g (J '' U) ∧
      (fun x : P => a + (x : X) + (u x : X)) '' U =
        (fun y : Q => b + (y : X) + (g y : X)) '' (J '' U) ∧
      (∀ x ∈ U, g (J x) = Qᗮ.orthogonalProjectionOnto (a - b + (x : X) + (u x : X))) ∧
      closedBall (0 : Q) (s / 2) ⊆ J '' U ∧ ContDiffOn ℝ n g V ∧
      (fun y : Q => b + (y : X) + (g y : X)) '' V ⊆
        (fun x : P => a + (x : X) + (u x : X)) '' U ∧
      (∀ y ∈ V, ‖g y‖ ≤ ((A * δ : ℝ≥0) : ℝ) * s ∧
        ‖fderiv ℝ g y‖ ≤ (A * δ : ℝ≥0)) ∧ IsOpen (J '' U) ∧
      (ContDiffOn ℝ 2 u U →
        (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 4 * (B : ℝ) * δ / (1000 * s)) →
          ContDiffOn ℝ 2 g (J '' U) ∧ ContDiffOn ℝ 2 g V ∧
            ∀ y ∈ V, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ ((A * δ : ℝ≥0) : ℝ) / s) := by
  have hn0 : n ≠ 0 := by intro h; subst n; norm_num at hn
  let U := ball (0 : P) (2 * s / 3)
  let V := ball (0 : Q) (s / 2)
  let J : P → Q := fun x => Q.orthogonalProjectionOnto (a - b + (x : X) + (u x : X))
  let A : ℝ≥0 := H₀ + 2 * G + 4 * B
  let d : ℝ≥0 := G * δ
  let e : ℝ≥0 := 2 * B * δ
  have hA : (A : ℝ) = H₀ + 2 * G + 4 * B := by
    simp only [A, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
  have hd : (d : ℝ) = (G : ℝ) * δ := rfl
  have he : (e : ℝ) = 2 * (B : ℝ) * δ := rfl
  have htotal : ((H₀ : ℝ) + 2 * G + 4 * B) * δ ≤ 1 / 100000 := by
    exact_mod_cast hsmall
  have hHδ : 0 ≤ (H₀ : ℝ) * δ := by positivity
  have hGδ : 0 ≤ (G : ℝ) * δ := by positivity
  have hBδ : 0 ≤ (B : ℝ) * δ := by positivity
  have hdsmall : (d : ℝ) ≤ 1 / 64 := by rw [hd]; nlinarith
  have hesmall : (e : ℝ) ≤ 1 / 64 := by rw [he]; nlinarith
  have hdlt : d < 1 := by exact_mod_cast (show (d : ℝ) < 1 by linarith)
  have helt : e < 1 := by exact_mod_cast (show (e : ℝ) < 1 by linarith)
  have hbudget : d * e ≤ e * (1 - d) := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_mul, NNReal.coe_sub hdlt.le, NNReal.coe_one]
    nlinarith [e.coe_nonneg]
  have hul : LipschitzOnWith e u U :=
    (convex_ball (0 : P) (2 * s / 3)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x hx => (hu.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt hn0)
      (fun x hx => NNReal.coe_le_coe.mp (hu1 x hx))
  obtain ⟨g, hg, himage, hparam, hheight, hfirst, hopen, hcover, hupgrade⟩ :=
    P.exists_regraph_over_nearby_affine_planes_with_fderiv_bound Q a b
      (δ := d) (ε := e) (c := e) isOpen_ball hu hn hul hgap hdlt helt hbudget
  let K : ℝ≥0 := (1 - e)⁻¹ * (1 - d)⁻¹
  have hK : (K : ℝ) ≤ 2 := by
    have hi (z : ℝ≥0) (hz : (z : ℝ) ≤ 1 / 64) : (1 - (z : ℝ))⁻¹ ≤ 64 / 63 := by
      apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - (z : ℝ))).mpr
      linarith
    have hprod := mul_le_mul (hi e hesmall) (hi d hdsmall)
      (inv_nonneg.mpr (by linarith : 0 ≤ 1 - (d : ℝ)))
      (by norm_num : (0 : ℝ) ≤ 64 / 63)
    simp only [K, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub helt.le,
      NNReal.coe_sub hdlt.le, NNReal.coe_one]
    exact hprod.trans (by norm_num)
  have hzeroU : (0 : P) ∈ U := mem_ball_self (by positivity)
  have hJ0 : ‖J 0‖ ≤ s / 100000 := by
    calc
      _ ≤ ‖a - b + (u 0 : X)‖ := by
        simpa only [J, ZeroMemClass.coe_zero, add_zero] using
          Q.norm_orthogonalProjectionOnto_apply_le (a - b + (u 0 : X))
      _ ≤ ‖a - b‖ + ‖u 0‖ := norm_add_le _ _
      _ ≤ (d : ℝ) * s + ((H₀ * δ : ℝ≥0) : ℝ) * s :=
        add_le_add horigin (hu0 0 hzeroU)
      _ ≤ s / 100000 := by
        rw [hd, NNReal.coe_mul]
        nlinarith [mul_le_mul_of_nonneg_right htotal hs.le]
  have hinner : closedBall (0 : P) (5 * s / 8) ⊆ U :=
    closedBall_subset_ball (by linarith)
  have hγ : (63 / 64 : ℝ) ^ 2 ≤ (1 - (e : ℝ)) * (1 - (d : ℝ)) := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have hcovered : closedBall (0 : Q) (s / 2) ⊆ J '' U := by
    intro y hy
    apply hcover 0 (5 * s / 8) (by positivity) hinner
    change dist y (J 0) ≤ (1 - (e : ℝ)) * (1 - (d : ℝ)) * (5 * s / 8)
    have hy' : ‖y‖ ≤ s / 2 := by simpa only [mem_closedBall, dist_zero_right] using hy
    have ht := dist_triangle y 0 (J 0)
    simp only [dist_zero_right, dist_zero_left] at ht
    have hm := mul_le_mul_of_nonneg_right hγ (by positivity : 0 ≤ 5 * s / 8)
    nlinarith
  have hV : V ⊆ J '' U := ball_subset_closedBall.trans hcovered
  have hnew : (fun y : Q => b + (y : X) + (g y : X)) '' V ⊆
      (fun x : P => a + (x : X) + (u x : X)) '' U := by
    rw [himage]
    exact image_mono hV
  refine ⟨g, hg, himage, hparam, hcovered, hg.mono hV, hnew, ?_, hopen, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hV hy
    have hxnorm : ‖x‖ ≤ s := by
      have hx' : ‖x‖ < 2 * s / 3 := by simpa only [U, mem_ball, dist_zero_right] using hx
      linarith
    have hproj : ‖Qᗮ.orthogonalProjectionOnto (a - b)‖ ≤ (d : ℝ) * s :=
      (Qᗮ.norm_orthogonalProjectionOnto_apply_le (a - b)).trans horigin
    refine ⟨?_, ?_⟩
    · apply (hheight x hx).trans
      calc
        _ ≤ (d : ℝ) * s + (d : ℝ) * s + ((H₀ * δ : ℝ≥0) : ℝ) * s := by
          gcongr
          exact hu0 x hx
        _ ≤ ((A * δ : ℝ≥0) : ℝ) * s := by
          rw [hd, NNReal.coe_mul, NNReal.coe_mul, hA]
          nlinarith [mul_nonneg hBδ hs.le]
    · apply (hfirst x hx).trans
      change ((d : ℝ) + e) * (K : ℝ) ≤ ((A * δ : ℝ≥0) : ℝ)
      calc
        _ ≤ ((d : ℝ) + e) * 2 := mul_le_mul_of_nonneg_left hK (by positivity)
        _ ≤ _ := by rw [hd, he, NNReal.coe_mul, hA]; nlinarith
  · intro hu₂ hu2
    let k : ℝ≥0 := ⟨4 * (B : ℝ) * δ / (1000 * s), by positivity⟩
    have hk : (k : ℝ) = 4 * (B : ℝ) * δ / (1000 * s) := rfl
    obtain ⟨hg₂, hsecond⟩ := hupgrade (κ := k) hu₂ hu2
    refine ⟨hg₂, hg₂.mono hV, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hV hy
    apply (hsecond x hx).trans
    change ((d : ℝ) + e) * d * k * (K : ℝ) ^ 3 + (k : ℝ) * (K : ℝ) ^ 2 ≤ _
    calc
      _ ≤ 1 * 1 * (k : ℝ) * 2 ^ 3 + (k : ℝ) * 2 ^ 2 := by
        gcongr
        · linarith
        · linarith
      _ = (48 * (B : ℝ) * δ / 1000) / s := by rw [hk]; field_simp; ring
      _ ≤ ((A * δ : ℝ≥0) : ℝ) / s := by
        apply (div_le_div_iff_of_pos_right hs).mpr
        rw [NNReal.coe_mul, hA]
        nlinarith

/-- A controlled graph on the radius `2s/3` disk regraphs onto the full radius
`s/2` disk with one common bound. The dimensionless budget includes the case
where all error coefficients vanish. -/
theorem exists_regraph_on_smaller_ball (a b : X) {u : P → Pᗮ}
    {B H₀ G δ : ℝ≥0} {s : ℝ} (hs : 0 < s)
    (hsmall : (H₀ + 2 * G + 4 * B) * δ ≤ 1 / 100000)
    (horigin : ‖a - b‖ ≤ ((G * δ : ℝ≥0) : ℝ) * s)
    (hgap : ‖P.starProjection - Q.starProjection‖ ≤ (G * δ : ℝ≥0))
    (hu : ContDiffOn ℝ 2 u (ball (0 : P) (2 * s / 3)))
    (hu0 : ∀ x ∈ ball (0 : P) (2 * s / 3), ‖u x‖ ≤ ((H₀ * δ : ℝ≥0) : ℝ) * s)
    (hu1 : ∀ x ∈ ball (0 : P) (2 * s / 3), ‖fderiv ℝ u x‖ ≤ (2 * B * δ : ℝ≥0))
    (hu2 : ∀ x ∈ ball (0 : P) (2 * s / 3),
      ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 4 * (B : ℝ) * δ / (1000 * s)) :
    let U := ball (0 : P) (2 * s / 3)
    let V := ball (0 : Q) (s / 2)
    let J : P → Q := fun x => Q.orthogonalProjectionOnto (a - b + (x : X) + (u x : X))
    let A : ℝ≥0 := H₀ + 2 * G + 4 * B
    ∃ g : Q → Qᗮ, ContDiffOn ℝ 2 g (J '' U) ∧
      (fun x : P => a + (x : X) + (u x : X)) '' U =
        (fun y : Q => b + (y : X) + (g y : X)) '' (J '' U) ∧
      (∀ x ∈ U, g (J x) = Qᗮ.orthogonalProjectionOnto (a - b + (x : X) + (u x : X))) ∧
      closedBall (0 : Q) (s / 2) ⊆ J '' U ∧ ContDiffOn ℝ 2 g V ∧
      (fun y : Q => b + (y : X) + (g y : X)) '' V ⊆
        (fun x : P => a + (x : X) + (u x : X)) '' U ∧
      ∀ y ∈ V, ‖g y‖ ≤ ((A * δ : ℝ≥0) : ℝ) * s ∧
        ‖fderiv ℝ g y‖ ≤ (A * δ : ℝ≥0) ∧
        ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ ((A * δ : ℝ≥0) : ℝ) / s := by
  obtain ⟨g, hg, himage, hparam, hcovered, hgV, hnew, hfirst, _hopen, hupgrade⟩ :=
    P.exists_regraph_on_smaller_ball_with_fderiv_bound Q a b hs hsmall horigin hgap
      hu (by norm_num) hu0 hu1
  obtain ⟨_hg₂, _hgV₂, hsecond⟩ := hupgrade hu hu2
  exact ⟨g, hg, himage, hparam, hcovered, hgV, hnew,
    fun y hy => ⟨(hfirst y hy).1, (hfirst y hy).2, hsecond y hy⟩⟩

end Submodule

/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.CutoffEnergy
import RicciFlow.Analysis.Parabolic.LocalCylinder.JetEnergyInequality

/-! # Cutoff absorption for actual higher-jet energies -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- A nonnegative actual scalar energy with a next-energy gradient bound
obeys cutoff absorption. The next energy and lower-order source are explicit
intermediate data; no division by either energy is used. -/
theorem cylinderOperator_cutoff_energy_le
    (a b : ℝ) (e : OrthonormalBasis ι ℝ E)
    (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (w : ℝ → E → ℝ) (χ : E → ℝ) (t : ℝ) (x : E) (z low : ℝ)
    {ell K r C : ℝ} (hell : 0 < ell) (hK : 0 ≤ K) (hr : 0 < r) (hr1 : r ≤ 1)
    (hC : 0 ≤ C) (hχ : ContDiffAt ℝ 2 χ x)
    (hwspace : ContDiffAt ℝ 2 (w t) x)
    (hw : 0 ≤ w t x) (hz : 0 ≤ z) (hlow : 0 ≤ low)
    (hgrad : ‖fderiv ℝ (w t) x‖ ^ 2 ≤ 4 * w t x * z)
    (hwt : DifferentiableWithinAt ℝ (fun s => w s x) (Icc a b) t)
    (hA : ∀ i j, |A t x i j| ≤ K)
    (hpos : ∀ z : ι → ℝ, 0 ≤ ∑ i, ∑ j, A t x i j * z i * z j)
    (hB : ‖drift t x‖ ≤ K) (hχ0 : 0 ≤ χ x) (hχ1 : χ x ≤ 1)
    (hD : ‖fderiv ℝ χ x‖ ≤ 2 / r)
    (hH : ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ 2 / r ^ 2)
    (henergy : cylinderOperator a b e A drift w t x ≤
      -ell * z +
        C * (w t x + low)) :
    cylinderOperator a b e A drift (fun s y => χ y ^ 2 * w s y) t x ≤
      (C + bernsteinCutoffCoefficient (Fintype.card ι) ell K / r ^ 2) *
        w t x + C * low := by
  let N : ℝ := Fintype.card ι
  have hχsq : ContDiffAt ℝ 2 (fun y => χ y ^ 2) x := hχ.pow 2
  have hid := cylinderOperator_mul a b e A drift (fun _ y => χ y ^ 2) w t x
    (differentiableWithinAt_const _) hwt hχsq hwspace
  have hsq := cylinderOperator_sq a b e A drift (fun _ y => χ y) t x
    (differentiableWithinAt_const _) hχ
  have hdχ : fderiv ℝ (fun y => χ y ^ 2) x = (2 * χ x) • fderiv ℝ χ x := by
    simp only [pow_two]
    rw [fderiv_fun_mul (hχ.differentiableAt (by norm_num))
      (hχ.differentiableAt (by norm_num))]
    module
  rw [hsq] at hid
  simp only [hdχ, _root_.smul_apply, smul_eq_mul] at hid
  have hcross : |∑ i, ∑ j, A t x i j *
      (2 * χ x * fderiv ℝ χ x (e i) * fderiv ℝ (w t) x (e j) +
        fderiv ℝ (w t) x (e i) * (2 * χ x * fderiv ℝ χ x (e j)))| ≤
      (8 * N ^ 2 * K / r) * χ x * ‖fderiv ℝ (w t) x‖ := by
    have h₁ := abs_coordinate_dual_contraction_le e (A t x)
      (fderiv ℝ χ x) (fderiv ℝ (w t) x) hK hA
    have h₂ := abs_coordinate_dual_contraction_le e (A t x)
      (fderiv ℝ (w t) x) (fderiv ℝ χ x) hK hA
    have he : (∑ i, ∑ j, A t x i j *
        (2 * χ x * fderiv ℝ χ x (e i) * fderiv ℝ (w t) x (e j) +
          fderiv ℝ (w t) x (e i) * (2 * χ x * fderiv ℝ χ x (e j)))) =
        2 * χ x * ((∑ i, ∑ j, A t x i j * fderiv ℝ χ x (e i) *
          fderiv ℝ (w t) x (e j)) +
          ∑ i, ∑ j, A t x i j * fderiv ℝ (w t) x (e i) * fderiv ℝ χ x (e j)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
        apply Finset.sum_congr rfl <;> intro j hj <;> ring
    rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * χ x)]
    calc
      _ ≤ 2 * χ x * (N ^ 2 * K * ‖fderiv ℝ χ x‖ * ‖fderiv ℝ (w t) x‖ +
          N ^ 2 * K * ‖fderiv ℝ (w t) x‖ * ‖fderiv ℝ χ x‖) := by
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂))
          (by positivity)
      _ ≤ 2 * χ x * (N ^ 2 * K * (2 / r) * ‖fderiv ℝ (w t) x‖ +
          N ^ 2 * K * ‖fderiv ℝ (w t) x‖ * (2 / r)) := by gcongr
      _ = _ := by ring
  have hy := cutoff_cross_young hell (show 0 ≤ 8 * N ^ 2 * K / r by positivity)
    hχ0 hw hz hgrad
  have hcut := cylinderOperator_spatial_cutoff_le a b e A drift χ t x hK hr hr1 hA hB hD hH
  have hpositive := hpos (fun i => fderiv ℝ χ x (e i))
  have hχ2 : χ x ^ 2 ≤ 1 := by nlinarith
  have hen := mul_le_mul_of_nonneg_left henergy (sq_nonneg (χ x))
  have hcut' := mul_le_mul_of_nonneg_left hcut (show 0 ≤ 2 * χ x * w t x by positivity)
  have hdiss := mul_nonneg (mul_nonneg (sq_nonneg (χ x)) hell.le) hz
  have hcs := mul_le_mul_of_nonneg_right hχ2 (mul_nonneg hC (add_nonneg hw hlow))
  have hc1 := mul_le_mul_of_nonneg_right hχ1
    (show 0 ≤ 2 * w t x * ((2 * N ^ 2 * K + 2 * K) / r ^ 2) by positivity)
  have hp := mul_nonneg hw hpositive
  have hcross' := neg_le_abs (∑ i, ∑ j, A t x i j *
      (2 * χ x * fderiv ℝ χ x (e i) * fderiv ℝ (w t) x (e j) +
        fderiv ℝ (w t) x (e i) * (2 * χ x * fderiv ℝ χ x (e j))))
  rw [hid]
  change _ ≤ (C + bernsteinCutoffCoefficient (Fintype.card ι) ell K / r ^ 2) * w t x + _
  have hnum : 2 * ((8 * N ^ 2 * K / r) ^ 2) / ell +
      2 * ((2 * N ^ 2 * K + 2 * K) / r ^ 2) =
      bernsteinCutoffCoefficient (Fintype.card ι) ell K / r ^ 2 := by
    dsimp [bernsteinCutoffCoefficient, N]
    field_simp
    ring
  have hnumw := congrArg (fun q : ℝ => q * w t x) hnum
  dsimp only [N] at hnumw
  dsimp only [N] at hen hy hcut' hcs hc1 hp hdiss ⊢
  dsimp only [N] at hnum hcross
  nlinarith only [hen, hy, hcut', hcs, hc1, hp, hdiss, hcross', hcross, hnumw]

/-- The cutoff absorption estimate for the actual k-th coordinate jet energy.
The actual differentiated-source bound remains explicit until its producer
from the original coefficient jet bounds is proved. -/
theorem cylinderOperator_cutoff_coordinateJetEnergy_le
    {a b t : ℝ} {U : Set E} (hU : IsOpen U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (u : ℝ → E → ℝ) (χ : E → ℝ) (k : ℕ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (ht : t ∈ Icc a b) {x : E} (hx : x ∈ U)
    {ell K J r : ℝ} (hell : 0 < ell) (hK : 0 ≤ K) (hr : 0 < r) (hr1 : r ≤ 1)
    (hχ : ContDiffAt ℝ 2 χ x) (hχ0 : 0 ≤ χ x) (hχ1 : χ x ≤ 1)
    (hD : ‖fderiv ℝ χ x‖ ≤ 2 / r)
    (hH : ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ 2 / r ^ 2)
    (hA : ∀ i j, |A t x i j| ≤ K) (hB : ‖drift t x‖ ≤ K)
    (helliptic : ∀ z : ι → ℝ, ell * (∑ i, z i ^ 2) ≤
      ∑ i, ∑ j, A t x i j * z i * z j)
    (hsource : (∑ v : Fin k → ι,
        cylinderOperator a b e A drift
          (fun s y => coordinateJetComponent e k (u s) v y) t x ^ 2) ≤
      J ^ 2 * ((∑ j ∈ Finset.range (k + 1), coordinateJetEnergy e j (u t) x) +
        coordinateJetEnergy e (k + 1) (u t) x)) :
    cylinderOperator a b e A drift
        (fun s y => χ y ^ 2 * coordinateJetEnergy e k (u s) y) t x ≤
      (2 * (1 + (1 + J ^ 2) / ell + ell) +
        bernsteinCutoffCoefficient (Fintype.card ι) ell K / r ^ 2) *
          coordinateJetEnergy e k (u t) x +
        (2 * (1 + (1 + J ^ 2) / ell + ell)) *
          ∑ j ∈ Finset.range k, coordinateJetEnergy e j (u t) x := by
  let w : ℝ → E → ℝ := fun s y => coordinateJetEnergy e k (u s) y
  have hw := contDiffOn_coordinateJetEnergy hU e k hu
  have hwspace : ContDiffAt ℝ 2 (w t) x :=
    ((hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht, hy⟩)).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hwt : DifferentiableWithinAt ℝ (fun s => w s x) (Icc a b) t :=
    (hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s hs => ⟨hs, hx⟩)).differentiableOn (by simp) t ht
  have hslice : ContDiffAt ℝ (k + 1) (u t) x :=
    ((hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht, hy⟩)).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hn (j : ℕ) : 0 ≤ coordinateJetEnergy e j (u t) x :=
    Finset.sum_nonneg (fun v _ => sq_nonneg _)
  have hpos (z : ι → ℝ) : 0 ≤ ∑ i, ∑ j, A t x i j * z i * z j :=
    (mul_nonneg hell.le (Finset.sum_nonneg (fun i _ => sq_nonneg _))).trans (helliptic z)
  have henergy := cylinderOperator_coordinateJetEnergy_le hU e A drift u k hu ht hx
    hell helliptic hsource
  rw [Finset.sum_range_succ] at henergy
  have he : cylinderOperator a b e A drift w t x ≤
      -ell * coordinateJetEnergy e (k + 1) (u t) x +
        (2 * (1 + (1 + J ^ 2) / ell + ell)) *
          (w t x + ∑ j ∈ Finset.range k, coordinateJetEnergy e j (u t) x) := by
    simpa only [w, add_comm] using henergy
  exact cylinderOperator_cutoff_energy_le a b e A drift w χ t x
    (coordinateJetEnergy e (k + 1) (u t) x)
    (∑ j ∈ Finset.range k, coordinateJetEnergy e j (u t) x)
    hell hK hr hr1 (by positivity) hχ hwspace (hn k) (hn (k + 1))
    (Finset.sum_nonneg (fun j _ => hn j))
    (norm_fderiv_coordinateJetEnergy_sq_le e k hslice) hwt hA hpos hB
    hχ0 hχ1 hD hH he

end RicciFlow.Analysis.Parabolic.LocalCylinder

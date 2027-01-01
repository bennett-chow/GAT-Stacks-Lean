/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Matrix.Basic

/-! # Quantitative elliptic and Young bounds for coordinate gradient energy -/
set_option autoImplicit false
noncomputable section
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

private theorem dual_sum_mul_sq_le (e : OrthonormalBasis ι ℝ E)
    (L M : E →L[ℝ] ℝ) : (∑ k, L (e k) * M (e k)) ^ 2 ≤ ‖L‖ ^ 2 * ‖M‖ ^ 2 := by
  simpa only [← e.norm_dual] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => L (e k)) (fun k => M (e k))

private theorem dual_sum_mul_le (e : OrthonormalBasis ι ℝ E)
    (L M : E →L[ℝ] ℝ) : (∑ k, L (e k) * M (e k)) ≤ ‖L‖ * ‖M‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  simpa only [mul_pow] using dual_sum_mul_sq_le e L M

private theorem dual_young (e : OrthonormalBasis ι ℝ E)
    (L M : E →L[ℝ] ℝ) {ell K : ℝ} (hell : 0 < ell)
    (hM : ‖M‖ ≤ K) (z : ℝ) :
    2 * z * (∑ k, L (e k) * M (e k)) ≤ ell * z ^ 2 + (K ^ 2 / ell) * ‖L‖ ^ 2 := by
  have hs := (dual_sum_mul_sq_le e L M).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM 2) (sq_nonneg ‖L‖))
  have hc : ell * ((K ^ 2 / ell) * ‖L‖ ^ 2) = K ^ 2 * ‖L‖ ^ 2 := by
    field_simp
  apply (mul_le_mul_iff_right₀ hell).mp
  nlinarith [sq_nonneg (ell * z - ∑ k, L (e k) * M (e k))]

/-- The coordinate gradient-energy expression has a coercive Hessian term and
an explicit common lower-order coefficient. Only first spatial coefficient
norms enter; the potential gradient and drift gradient are both retained. -/
theorem coordinate_gradient_energy_algebra
    (e : OrthonormalBasis ι ℝ E) (A : Matrix ι ι ℝ)
    (L : E →L[ℝ] ℝ) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (DA : ι → ι → E →L[ℝ] ℝ) (DB : E →L[ℝ] E) (Dc : E →L[ℝ] ℝ)
    (u c : ℝ) {ell K : ℝ} (hell : 0 < ell)
    (helliptic : ∀ z : ι → ℝ, ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A i j * z i * z j)
    (hDA : ∀ i j, ‖DA i j‖ ≤ K) (hDB : ‖DB‖ ≤ K) (hDc : ‖Dc‖ ≤ K) (hc : c ≤ K) :
    2 * (∑ k, L (e k) *
      (c * L (e k) + u * Dc (e k) + (∑ i, ∑ j, DA i j (e k) * H (e i) (e j)) +
        L (DB (e k)))) -
      2 * (∑ k, ∑ i, ∑ j, A i j * H (e i) (e k) * H (e j) (e k)) ≤
      -ell * (∑ i, ∑ j, H (e i) (e j) ^ 2) +
        (((Fintype.card ι : ℝ) ^ 2 * K ^ 2 / ell) + 4 * K + K ^ 2) * ‖L‖ ^ 2 + u ^ 2 := by
  let w := ‖L‖ ^ 2
  let z := ∑ i, ∑ j, H (e i) (e j) ^ 2
  have hw : 0 ≤ w := sq_nonneg _
  have hz : 0 ≤ z := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hprincipal : ell * z ≤ ∑ k, ∑ i, ∑ j, A i j * H (e i) (e k) * H (e j) (e k) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
      helliptic (fun i => H (e i) (e k)))
    rw [← Finset.mul_sum] at h
    have he : (∑ k, ∑ i, H (e i) (e k) ^ 2) = z := Finset.sum_comm
    rwa [he] at h
  have hleading : 2 * (∑ k, L (e k) * (∑ i, ∑ j, DA i j (e k) * H (e i) (e j))) ≤
      ell * z + ((Fintype.card ι : ℝ) ^ 2 * K ^ 2 / ell) * w := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
        dual_young e L (DA i j) hell (hDA i j) (H (e i) (e j))))
    have hr : (∑ i, ∑ j, (ell * H (e i) (e j) ^ 2 + (K ^ 2 / ell) * ‖L‖ ^ 2)) =
        ell * z + ((Fintype.card ι : ℝ) ^ 2 * K ^ 2 / ell) * w := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      dsimp [z, w]
      ring
    rw [hr] at h
    convert h using 1
    simp only [Finset.mul_sum]
    calc
      (∑ k, ∑ i, ∑ j, 2 * (L (e k) * (DA i j (e k) * H (e i) (e j)))) =
          ∑ i, ∑ k, ∑ j, 2 * (L (e k) * (DA i j (e k) * H (e i) (e j))) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro k hk
        ring
  have hpotential : 2 * (∑ k, L (e k) * (c * L (e k))) ≤ 2 * K * w := by
    have he : (∑ k, L (e k) * (c * L (e k))) = c * w := by
      rw [show w = ∑ k, L (e k) ^ 2 from e.norm_dual L]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right hc hw]
  have hpotentialDeriv : 2 * (∑ k, L (e k) * (u * Dc (e k))) ≤ u ^ 2 + K ^ 2 * w := by
    have hs := (dual_sum_mul_sq_le e L Dc).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hDc 2) hw)
    have he : (∑ k, L (e k) * (u * Dc (e k))) = u * (∑ k, L (e k) * Dc (e k)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [he]
    dsimp [w] at *
    nlinarith [sq_nonneg (u - ∑ k, L (e k) * Dc (e k))]
  have hdrift : 2 * (∑ k, L (e k) * L (DB (e k))) ≤ 2 * K * w := by
    have hnorm : ‖L.comp DB‖ ≤ ‖L‖ * K :=
      (ContinuousLinearMap.opNorm_comp_le L DB).trans
        (mul_le_mul_of_nonneg_left hDB (norm_nonneg _))
    have h := (dual_sum_mul_le e L (L.comp DB)).trans
      (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
    change (∑ k, L (e k) * L (DB (e k))) ≤ ‖L‖ * (‖L‖ * K) at h
    dsimp [w]
    nlinarith
  simp only [mul_add, Finset.sum_add_distrib]
  change _ ≤ -ell * z + _ * w + u ^ 2
  nlinarith only [hprincipal, hleading, hpotential, hpotentialDeriv, hdrift]

end RicciFlow.Analysis.Parabolic.LocalCylinder

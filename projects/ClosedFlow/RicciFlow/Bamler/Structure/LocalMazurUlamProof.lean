/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatIsometricActionGeneratorChildren

/-! # (β1a-1b): local Mazur–Ulam in `ℝ^d`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7138.
Proves the route child `LocalMazurUlamStatement` (`FlatIsometricActionGeneratorChildren.lean`).
Instead of midpoints, polarization: a distance-preserving `f` on `U` preserves
`⟨f x - f x₀, f y - f x₀⟩ = ⟨x - x₀, y - x₀⟩`. The vectors `wᵢ = (f(x₀ + r eᵢ) - f x₀) / r` are
orthonormal, the linear isometry `L eᵢ = wᵢ` satisfies `⟨f x - f x₀, L h⟩ = |h|²` for
`h = x - x₀`, and so `|f x - f x₀ - L h|² = 0`. Convexity of `U` is not used.
-/

set_option autoImplicit false
noncomputable section
open Set Metric
universe u
namespace RicciFlow.Bamler.Structure
namespace LocalMazurUlamProof

/-- Polarization in a real inner product space. -/
theorem inner_eq_norm_sq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (a b : G) :
    inner ℝ a b = (‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2) / 2 := by
  rw [norm_sub_sq_real]
  ring

/-- A distance-preserving map preserves inner products of differences from a base point. -/
theorem inner_sub_eq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {U : Set G}
    (f : G → G) (hf : ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) = dist x y) {x₀ x y : G}
    (h₀ : x₀ ∈ U) (hx : x ∈ U) (hy : y ∈ U) :
    inner ℝ (f x - f x₀) (f y - f x₀) = inner ℝ (x - x₀) (y - x₀) := by
  rw [inner_eq_norm_sq, inner_eq_norm_sq, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    ← dist_eq_norm, hf x hx x₀ h₀, hf y hy x₀ h₀, hf x hx y hy]

end LocalMazurUlamProof

open LocalMazurUlamProof in
/-- **(β1a-1b) proved: local Mazur–Ulam.** -/
theorem localMazurUlam : LocalMazurUlamStatement := by
  intro d U f hUo _ hf
  rcases U.eq_empty_or_nonempty with hU | ⟨x₀, hx₀⟩
  · exact ⟨AffineIsometryEquiv.refl ℝ _, by simp [hU]⟩
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨AffineIsometryEquiv.refl ℝ _, fun x _ => ?_⟩
    exact PiLp.ext fun i => Fin.elim0 i
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀
  have hr : 0 < ρ / 2 := half_pos hρ
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hmem : ∀ i, x₀ + (ρ / 2) • e i ∈ U := fun i => hball (by
    rw [mem_ball, dist_self_add_left, norm_smul, e.orthonormal.1 i, mul_one, Real.norm_eq_abs,
      abs_of_pos hr]
    linarith)
  let w : Fin d → EuclideanSpace ℝ (Fin d) := fun i =>
    (ρ / 2)⁻¹ • (f (x₀ + (ρ / 2) • e i) - f x₀)
  have hw_inner : ∀ x ∈ U, ∀ i, inner ℝ (f x - f x₀) (w i) = inner ℝ (x - x₀) (e i) := by
    intro x hx i
    simp only [w]
    rw [real_inner_smul_right, inner_sub_eq f hf hx₀ hx (hmem i), add_sub_cancel_left,
      real_inner_smul_right, inv_mul_cancel_left₀ hr.ne']
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := hw_inner _ (hmem i) j
    rw [add_sub_cancel_left, real_inner_smul_left] at h
    change inner ℝ ((ρ / 2)⁻¹ • (f (x₀ + (ρ / 2) • e i) - f x₀)) (w j) = _
    rw [real_inner_smul_left, h, inv_mul_cancel_left₀ hr.ne']
    exact orthonormal_iff_ite.mp e.orthonormal i j
  have hcard : Fintype.card (Fin d) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simp
  let wb : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    (basisOfOrthonormalOfCardEqFinrank hw hcard).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hw)
  have hwb : ∀ i, wb i = w i := fun i => by
    simp [wb, coe_basisOfOrthonormalOfCardEqFinrank]
  let L := e.equiv wb (Equiv.refl _)
  have hL : ∀ h, L h = ∑ i, e.repr h i • w i := fun h => by
    simp only [L, OrthonormalBasis.equiv_apply, Equiv.refl_apply, hwb]
  have hkey : ∀ x ∈ U, f x = L (x - x₀) + f x₀ := by
    intro x hx
    have ha : ‖f x - f x₀‖ = ‖x - x₀‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, hf x hx x₀ hx₀]
    have hLh : ‖L (x - x₀)‖ = ‖x - x₀‖ := L.norm_map _
    have hin : inner ℝ (f x - f x₀) (L (x - x₀)) = ‖x - x₀‖ ^ 2 := by
      rw [hL, inner_sum, ← real_inner_self_eq_norm_sq, ← e.sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right, hw_inner x hx i, OrthonormalBasis.repr_apply_apply, mul_comm]
    have hsq : ‖(f x - f x₀) - L (x - x₀)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, ha, hLh, hin]
      ring
    have h0 : (f x - f x₀) - L (x - x₀) = 0 := by
      rwa [sq_eq_zero_iff, norm_eq_zero] at hsq
    rw [sub_eq_zero] at h0
    rw [← h0]
    abel
  refine ⟨L.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ _ (f x₀ - L x₀)),
    fun x hx => ?_⟩
  simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv, AffineIsometryEquiv.coe_constVAdd,
    vadd_eq_add]
  rw [hkey x hx, map_sub]
  abel

end RicciFlow.Bamler.Structure

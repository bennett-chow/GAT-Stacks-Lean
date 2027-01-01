/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.SpectralApproximation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Positivity

/-!
# Minimizing Gram directions with normal coercivity

A lower bound on every orthonormal (k+1)-frame selects a minimizing rank-k
direction with orthogonal tangent and normal images. The normal bound follows
from ordered eigenvalues; no spectral gap is assumed. Rank zero is included,
and k is strictly below the source dimension.
Source: working2026-10-26-v80, Chapter7, `l:gram_affine_residual`.
-/

open Set Module
open scoped BigOperators NNReal RealInnerProductSpace
noncomputable section

namespace ContinuousLinearMap

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Choose a minimizing `k`-plane for an actual map's squared directional
energy. Its tangential and normal images are orthogonal, and a uniform lower
bound on `(k+1)`-frame energy gives squared normal coercivity. The returned
orthonormal frame spans the same plane and realizes the tangential minimum.

The strict rank assumption ensures that the lower-frame hypothesis is not
vacuous. The full-rank case is the separate elementary choice `P = ⊤`, whose
normal space is zero; no nonexistent larger frame is used in that case. -/
theorem exists_minimizing_plane_of_frame_energy_lower_bound
    (A : E →L[ℝ] F) {k : ℕ} (hk : k < finrank ℝ E) (α : ℝ≥0)
    (hframe : ∀ w : Fin (k + 1) → E, Orthonormal ℝ w →
      (α : ℝ) ≤ ∑ i, ‖A (w i)‖ ^ 2) :
    ∃ P : Submodule ℝ E, finrank ℝ P = k ∧
      (∃ w : Fin k → E, Orthonormal ℝ w ∧ Submodule.span ℝ (range w) = P ∧
        ∀ z : Fin k → E, Orthonormal ℝ z →
          (∑ i, ‖A (w i)‖ ^ 2) ≤ ∑ i, ‖A (z i)‖ ^ 2) ∧
      (∀ p ∈ P, ∀ v ∈ Pᗮ, ⟪A p, A v⟫ = 0) ∧
      ∀ v ∈ Pᗮ, ((α : ℝ) / ((k : ℝ) + 1)) * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 := by
  classical
  let G : E →ₗ[ℝ] E := (A.adjoint.comp A).toLinearMap
  have hGinner (x y : E) : ⟪G x, y⟫ = ⟪A x, A y⟫ := by
    exact A.adjoint_inner_left y (A x)
  have hG : G.IsSymmetric := by
    intro x y
    change ⟪A.adjoint (A x), y⟫ = ⟪x, A.adjoint (A y)⟫
    rw [A.adjoint_inner_left, A.adjoint_inner_right]
  let T : E →ₗ[ℝ] E := -G
  have hT : T.IsSymmetric := by
    simpa only [T, zero_sub] using LinearMap.IsSymmetric.zero.sub hG
  have hTinner (v : E) : ⟪T v, v⟫ = -‖A v‖ ^ 2 := by
    change ⟪-G v, v⟫ = -‖A v‖ ^ 2
    rw [inner_neg_left, hGinner, real_inner_self_eq_norm_sq]
  let b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E := hT.eigenvectorBasis rfl
  let a : Fin (finrank ℝ E) → ℝ := fun i ↦ -hT.eigenvalues rfl i
  have ha : Monotone a := by
    intro i j hij
    exact neg_le_neg (hT.eigenvalues_antitone rfl hij)
  have hGb (i : Fin (finrank ℝ E)) : G (b i) = a i • b i := by
    have hi : -G (b i) = hT.eigenvalues rfl i • b i :=
      hT.apply_eigenvectorBasis rfl i
    simpa only [neg_neg, a, neg_smul] using congrArg Neg.neg hi
  have hAb (i : Fin (finrank ℝ E)) : ‖A (b i)‖ ^ 2 = a i := by
    have hi := hGinner (b i) (b i)
    rw [hGb, real_inner_smul_left, real_inner_self_eq_norm_sq,
      b.norm_eq_one, one_pow, mul_one] at hi
    simpa only [real_inner_self_eq_norm_sq] using hi.symm
  have henergy (v : E) : ‖A v‖ ^ 2 = ∑ i, a i * ⟪b i, v⟫ ^ 2 := by
    calc
      ‖A v‖ ^ 2 = -⟪T v, v⟫ := by rw [hTinner, neg_neg]
      _ = ∑ i, a i * ⟪b i, v⟫ ^ 2 := by
        rw [hT.inner_self_eq_sum_eigenvalues_mul_sq rfl]
        simp only [a, b, neg_mul, Finset.sum_neg_distrib]
  let w : Fin k → E := fun i ↦ b (Fin.castLE hk.le i)
  have hw : Orthonormal ℝ w := b.orthonormal.comp _ (Fin.castLE_injective hk.le)
  let P : Submodule ℝ E := Submodule.span ℝ (range w)
  have hdim : finrank ℝ P = k := by
    simpa only [P, Fintype.card_fin] using finrank_span_eq_card hw.linearIndependent
  have hminimal (z : Fin k → E) (hz : Orthonormal ℝ z) :
      (∑ i, ‖A (w i)‖ ^ 2) ≤ ∑ i, ‖A (z i)‖ ^ 2 := by
    have hs : (∑ j : Fin k, ⟪T (z j), z j⟫) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin (finrank ℝ E) ↦ i.val < k),
          hT.eigenvalues rfl i := by
      simpa only [Fintype.card_fin] using hT.sum_inner_le_sum_eigenvalues rfl hz
    rw [← hT.sum_inner_eigenvectorBasis rfl hk.le] at hs
    change (∑ j : Fin k, ⟪T (z j), z j⟫) ≤ ∑ j : Fin k, ⟪T (w j), w j⟫ at hs
    simp_rw [hTinner] at hs
    simpa only [Finset.sum_neg_distrib, neg_le_neg_iff] using hs
  have hinvariant : P ≤ P.comap G := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change G (b (Fin.castLE hk.le i)) ∈ P
    rw [hGb]
    exact P.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have horth : ∀ p ∈ P, ∀ v ∈ Pᗮ, ⟪A p, A v⟫ = 0 := by
    intro p hp v hv
    rw [← hGinner]
    have hGp : G p ∈ P := by
      change p ∈ P.comap G
      exact hinvariant hp
    exact (P.mem_orthogonal v).mp hv (G p) hGp
  let ik : Fin (finrank ℝ E) := ⟨k, hk⟩
  have hk₁ : k + 1 ≤ finrank ℝ E := Nat.succ_le_of_lt hk
  let w₁ : Fin (k + 1) → E := fun i ↦ b (Fin.castLE hk₁ i)
  have hw₁ : Orthonormal ℝ w₁ := b.orthonormal.comp _ (Fin.castLE_injective hk₁)
  have halpha : (α : ℝ) ≤ ((k : ℝ) + 1) * a ik := by
    calc
      (α : ℝ) ≤ ∑ i : Fin (k + 1), ‖A (w₁ i)‖ ^ 2 := hframe w₁ hw₁
      _ ≤ ∑ _i : Fin (k + 1), a ik := by
        apply Finset.sum_le_sum
        intro i _
        change ‖A (b (Fin.castLE hk₁ i))‖ ^ 2 ≤ a ik
        rw [hAb]
        exact ha (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ i.isLt))
      _ = ((k : ℝ) + 1) * a ik := by simp
  have hden : 0 < (k : ℝ) + 1 := by positivity
  have hlower : (α : ℝ) / ((k : ℝ) + 1) ≤ a ik := by
    apply (div_le_iff₀ hden).mpr
    simpa only [mul_comm] using halpha
  have hnormal (v : E) (hv : v ∈ Pᗮ) :
      ((α : ℝ) / ((k : ℝ) + 1)) * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 := by
    rw [henergy, ← b.sum_sq_inner_right v, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i.val < k
    · have hbi : b i ∈ P := by
        have hwi : w ⟨i.val, hi⟩ = b i := by
          dsimp only [w]
          congr 1
        rw [← hwi]
        exact Submodule.subset_span ⟨_, rfl⟩
      have hzero : ⟪b i, v⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hbi hv
      simp only [hzero, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
    · have hki : ik ≤ i := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hi)
      exact mul_le_mul_of_nonneg_right (hlower.trans (ha hki)) (sq_nonneg _)
  exact ⟨P, hdim, ⟨w, hw, rfl, hminimal⟩, horth, hnormal⟩

end ContinuousLinearMap
end

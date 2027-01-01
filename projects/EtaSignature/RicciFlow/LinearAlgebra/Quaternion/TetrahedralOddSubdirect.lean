/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralOddTransport

/-! # Oriented normalization and sharp freeness at odd cubic left orders -/

namespace IndexTheory.SphericalCotangentDefect

open BinaryTetrahedral.CyclicSubdirect
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

variable (m : ℕ) [NeZero m] (hm : Odd m)
  (H : Subgroup (Multiplicative (ZMod (3 * m)) × BinaryTetrahedral.Group))
  (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
  (hright : Function.Surjective (Prod.snd ∘ H.subtype))

include hm hleft hright in
/-- A proper odd cubic presentation has a positive intertwiner to the accepted effective model.
Both action equations use the same specified group equivalence. -/
theorem exists_tetrahedralOddSubdirect_intertwiner (hproper : H ≠ ⊤) :
    ∃ (e : TetrahedralCyclicEffective (3 * m) H ≃* BinaryTetrahedral.CubicLink.Effective m)
      (C : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det C.toLinearEquiv.toLinearMap = 1 ∧
        (∀ g, tetrahedralCubicLinkAction m (e g) * C =
          C * tetrahedralCyclicAction (3 * m) H g) ∧
        (∀ g, tetrahedralCyclicAction (3 * m) H (e.symm g) * C⁻¹ =
          C⁻¹ * tetrahedralCubicLinkAction m g) := by
  have hn : Odd (3 * m) := (by decide : Odd 3).mul hm
  have aux (N : ℕ) [NeZero N] (hN : N = 6 * m) :
      ∀ (K : Subgroup (Multiplicative (ZMod N) × BinaryTetrahedral.Group)),
      Function.Surjective (Prod.fst ∘ K.subtype) →
      Function.Surjective (Prod.snd ∘ K.subtype) → K ≠ ⊤ →
      ∃ (e : TetrahedralCyclicEffective N K ≃*
          BinaryTetrahedral.CubicLink.Effective m)
        (C : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det C.toLinearEquiv.toLinearMap = 1 ∧
          (∀ g, tetrahedralCubicLinkAction m (e g) * C =
            C * tetrahedralCyclicAction N K g) ∧
          (∀ g, tetrahedralCyclicAction N K (e.symm g) * C⁻¹ =
            C⁻¹ * tetrahedralCubicLinkAction m g) := by
    subst N
    exact exists_tetrahedralSubdirect_intertwiner m
  obtain ⟨e, C, hC, he, _⟩ := aux (2 * (3 * m)) (by omega) (oddPullback (3 * m) hn H)
    (oddPullback_fst_surjective _ _ _ hleft) (oddPullback_snd_surjective _ _ _ hright)
    (fun h => hproper ((oddPullback_eq_top_iff _ _ _).mp h))
  let E := (tetrahedralOddEffectiveEquiv (3 * m) hn H).symm.trans e
  have hE (g : TetrahedralCyclicEffective (3 * m) H) :
      tetrahedralCubicLinkAction m (E g) * C = C * tetrahedralCyclicAction (3 * m) H g := by
    rw [show E g = e ((tetrahedralOddEffectiveEquiv (3 * m) hn H).symm g) from rfl,
      he, tetrahedralCyclicAction_oddEffectiveEquiv_symm]
  refine ⟨E, C, hC, hE, ?_⟩
  intro g
  have h := hE (E.symm g)
  rw [E.apply_symm_apply] at h
  apply mul_left_cancel (a := C)
  rw [← mul_assoc, ← h]
  simp [mul_assoc]

include hm hleft hright in
/-- Positive standard-matrix conjugacy for both directions of odd presentation transport. -/
theorem exists_tetrahedralOddSubdirect_matrix_conjugacy (hproper : H ≠ ⊤) :
    ∃ (e : TetrahedralCyclicEffective (3 * m) H ≃* BinaryTetrahedral.CubicLink.Effective m)
      (P : Matrix (Fin 4) (Fin 4) ℝ), P.transpose * P = 1 ∧ P.det = 1 ∧
        (∀ g, standardMatrix (tetrahedralCyclicAction (3 * m) H g).toLinearEquiv.toLinearMap =
          P * standardMatrix (tetrahedralCubicLinkAction m (e g)).toLinearEquiv.toLinearMap *
            P.transpose) ∧
        (∀ g, standardMatrix (tetrahedralCubicLinkAction m g).toLinearEquiv.toLinearMap =
          P.transpose * standardMatrix
            (tetrahedralCyclicAction (3 * m) H (e.symm g)).toLinearEquiv.toLinearMap * P) := by
  obtain ⟨e, C, hC, he, _⟩ :=
    exists_tetrahedralOddSubdirect_intertwiner m hm H hleft hright hproper
  let P := (standardMatrix C.toLinearEquiv.toLinearMap).transpose
  have hP : P.transpose * P = 1 :=
    mul_eq_one_comm.mp (standardMatrix_linearIsometryEquiv_orthogonal C)
  have hmat (g : TetrahedralCyclicEffective (3 * m) H) :
      standardMatrix (tetrahedralCyclicAction (3 * m) H g).toLinearEquiv.toLinearMap =
        P * standardMatrix (tetrahedralCubicLinkAction m (e g)).toLinearEquiv.toLinearMap *
          P.transpose := standardMatrix_eq_conj_of_intertwining _ _ _ (he g)
  refine ⟨e, P, hP, ?_, hmat, ?_⟩
  · rw [Matrix.det_transpose, det_standardMatrix]
    exact hC
  · intro g
    rw [hmat, e.apply_symm_apply]
    simp only [← Matrix.mul_assoc, hP, Matrix.one_mul]
    rw [Matrix.mul_assoc, hP, Matrix.mul_one]

include hm hleft hright in
/-- Sharp freeness for all odd cubic left orders, including the full product. -/
theorem tetrahedralOddSubdirectAction_free_iff :
    (∀ g : TetrahedralCyclicEffective (3 * m) H, ∀ x : S3,
      tetrahedralCyclicAction (3 * m) H g (x : E4) = x → g = 1) ↔ H ≠ ⊤ ∧ 3 ∣ m := by
  have hn : Odd (3 * m) := (by decide : Odd 3).mul hm
  rw [tetrahedralCyclicAction_odd_free_iff (3 * m) hn H]
  have aux (N : ℕ) [NeZero N] (hN : N = 6 * m) :
      ∀ (K : Subgroup (Multiplicative (ZMod N) × BinaryTetrahedral.Group)),
      Function.Surjective (Prod.fst ∘ K.subtype) →
      Function.Surjective (Prod.snd ∘ K.subtype) →
      ((∀ g : TetrahedralCyclicEffective N K, ∀ x : S3,
        tetrahedralCyclicAction N K g (x : E4) = x → g = 1) ↔
          K ≠ ⊤ ∧ Odd m ∧ 3 ∣ m) := by
    subst N
    exact tetrahedralSubdirectAction_free_iff m
  rw [aux (2 * (3 * m)) (by omega) _ (oddPullback_fst_surjective _ _ _ hleft)
    (oddPullback_snd_surjective _ _ _ hright)]
  simp only [ne_eq, oddPullback_eq_top_iff, hm, true_and]

include hm hleft hright in
/-- Freeness on the sharp odd linked domain. -/
theorem tetrahedralOddSubdirectAction_free (hproper : H ≠ ⊤) (h3 : 3 ∣ m) :
    ∀ g : TetrahedralCyclicEffective (3 * m) H, ∀ x : S3,
      tetrahedralCyclicAction (3 * m) H g (x : E4) = x → g = 1 :=
  (tetrahedralOddSubdirectAction_free_iff m hm H hleft hright).mpr ⟨hproper, h3⟩

include hm hleft hright in
/-- The actual proper effective group has order `24m` at odd left order `3m`. -/
theorem tetrahedralOddEffective_card (hproper : H ≠ ⊤) :
    Nat.card (TetrahedralCyclicEffective (3 * m) H) = 24 * m := by
  obtain ⟨e, _, _, _, _⟩ :=
    exists_tetrahedralOddSubdirect_intertwiner m hm H hleft hright hproper
  rw [Nat.card_congr e.toEquiv, BinaryTetrahedral.CubicLink.effective_card]

end IndexTheory.SphericalCotangentDefect

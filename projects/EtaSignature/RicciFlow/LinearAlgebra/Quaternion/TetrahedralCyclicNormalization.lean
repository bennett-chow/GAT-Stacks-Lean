/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralCyclicCoverage
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralCyclicFreeness

/-! # Selecting the normalized linked model from an arbitrary free subdirect action -/

namespace IndexTheory.SphericalCotangentDefect

open BinaryTetrahedral.CyclicSubdirect
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

/-- Freeness and proper subdirectness determine a positive linked parameter and an
actual positive intertwiner, without requiring a normalization choice from the caller. -/
theorem exists_tetrahedralCyclicProper_normalization (n : ℕ) [NeZero n]
    (H : Subgroup (Multiplicative (ZMod n) × BinaryTetrahedral.Group))
    (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
    (hright : Function.Surjective (Prod.snd ∘ H.subtype)) (hproper : H ≠ ⊤)
    (hfree : ∀ g : TetrahedralCyclicEffective n H, ∀ x : S3,
      tetrahedralCyclicAction n H g (x : E4) = x → g = 1) :
    ∃ m : ℕ+, Odd (m : ℕ) ∧ 3 ∣ (m : ℕ) ∧ (n = 3 * m ∨ n = 6 * m) ∧
      ∃ (e : TetrahedralCyclicEffective n H ≃* BinaryTetrahedral.CubicLink.Effective m)
        (C : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det C.toLinearEquiv.toLinearMap = 1 ∧
          (∀ g, tetrahedralCubicLinkAction m (e g) * C = C * tetrahedralCyclicAction n H g) ∧
          (∀ g, tetrahedralCyclicAction n H (e.symm g) * C⁻¹ =
            C⁻¹ * tetrahedralCubicLinkAction m g) := by
  have hf := (tetrahedralCyclicSubdirectAction_free_iff n H hleft hright).mp hfree
  have h9 : 9 ∣ n := by
    rcases hf with h | h
    · exact (hproper h.1).elim
    · exact h.2.1
  have h4 : ¬4 ∣ n := by rcases hf with h | h <;> exact h.2.2
  obtain ⟨m, rfl⟩ := three_dvd_of_proper n H hleft hright hproper
  have hm0 : m ≠ 0 := by intro h; exact NeZero.ne (3 * m) (by simp [h])
  let : NeZero m := ⟨hm0⟩
  by_cases hm : Odd m
  · have h3 : 3 ∣ m := by omega
    refine ⟨⟨m, Nat.pos_of_ne_zero hm0⟩, hm, h3, Or.inl rfl, ?_⟩
    exact exists_tetrahedralOddSubdirect_intertwiner m hm H hleft hright hproper
  · have heven : 2 ∣ m := by rw [Nat.odd_iff] at hm; omega
    obtain ⟨k, rfl⟩ := heven
    have hk0 : k ≠ 0 := by intro h; exact hm0 (by simp [h])
    let : NeZero k := ⟨hk0⟩
    have hk : Odd k := by rw [Nat.odd_iff]; omega
    have hk3 : 3 ∣ k := by omega
    have aux (N : ℕ) [NeZero N] (hN : N = 6 * k)
        (K : Subgroup (Multiplicative (ZMod N) × BinaryTetrahedral.Group))
        (hl : Function.Surjective (Prod.fst ∘ K.subtype))
        (hr : Function.Surjective (Prod.snd ∘ K.subtype)) (hp : K ≠ ⊤) :
        ∃ (e : TetrahedralCyclicEffective N K ≃* BinaryTetrahedral.CubicLink.Effective k)
          (C : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det C.toLinearEquiv.toLinearMap = 1 ∧
            (∀ g, tetrahedralCubicLinkAction k (e g) * C = C * tetrahedralCyclicAction N K g) ∧
            (∀ g, tetrahedralCyclicAction N K (e.symm g) * C⁻¹ =
              C⁻¹ * tetrahedralCubicLinkAction k g) := by
      subst N
      exact exists_tetrahedralSubdirect_intertwiner k K hl hr hp
    refine ⟨⟨k, Nat.pos_of_ne_zero hk0⟩, hk, hk3, Or.inr (by change 3 * (2 * k) = 6 * k; omega), ?_⟩
    exact aux (3 * (2 * k)) (by omega) H hleft hright hproper

end IndexTheory.SphericalCotangentDefect

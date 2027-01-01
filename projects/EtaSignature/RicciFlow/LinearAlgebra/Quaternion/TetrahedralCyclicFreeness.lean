/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralCyclicProduct
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralOddSubdirect

/-! # Sharp freeness of every tetrahedral subdirect presentation -/

namespace IndexTheory.SphericalCotangentDefect

open BinaryTetrahedral.CyclicSubdirect
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

/-- The sharp arithmetic classification for every positive cyclic left order.
The group is an actual subdirect subgroup; the action is divided by its actual kernel. -/
theorem tetrahedralCyclicSubdirectAction_free_iff (n : ℕ) [NeZero n]
    (H : Subgroup (Multiplicative (ZMod n) × BinaryTetrahedral.Group))
    (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
    (hright : Function.Surjective (Prod.snd ∘ H.subtype)) :
    (∀ g : TetrahedralCyclicEffective n H, ∀ x : S3,
      tetrahedralCyclicAction n H g (x : E4) = x → g = 1) ↔
      (H = ⊤ ∧ ¬3 ∣ n ∧ ¬4 ∣ n) ∨ (H ≠ ⊤ ∧ 9 ∣ n ∧ ¬4 ∣ n) := by
  by_cases htop : H = ⊤
  · subst H
    simpa only [true_and, ne_eq, not_true_eq_false, false_and, or_false] using
      tetrahedralCyclicProduct_free_iff n
  · have h3 := three_dvd_of_proper n H hleft hright htop
    obtain ⟨m, rfl⟩ := h3
    have hm0 : m ≠ 0 := by intro h; exact NeZero.ne (3 * m) (by simp [h])
    let : NeZero m := ⟨hm0⟩
    by_cases hm : Odd m
    · rw [tetrahedralOddSubdirectAction_free_iff m hm H hleft hright]
      have hm' := Nat.odd_iff.mp hm
      simp only [ne_eq, htop, not_false_eq_true, false_and, true_and, false_or]
      omega
    · have heven : 2 ∣ m := by
        rw [Nat.odd_iff] at hm
        omega
      obtain ⟨k, rfl⟩ := heven
      have hk0 : k ≠ 0 := by intro h; exact hm0 (by simp [h])
      let : NeZero k := ⟨hk0⟩
      have aux (N : ℕ) [NeZero N] (hN : N = 6 * k)
          (K : Subgroup (Multiplicative (ZMod N) × BinaryTetrahedral.Group))
          (hl : Function.Surjective (Prod.fst ∘ K.subtype))
          (hr : Function.Surjective (Prod.snd ∘ K.subtype)) :
          (∀ g : TetrahedralCyclicEffective N K, ∀ x : S3,
            tetrahedralCyclicAction N K g (x : E4) = x → g = 1) ↔
              K ≠ ⊤ ∧ Odd k ∧ 3 ∣ k := by
        subst N
        exact tetrahedralSubdirectAction_free_iff k K hl hr
      rw [aux (3 * (2 * k)) (by omega) H hleft hright]
      simp only [ne_eq, htop, not_false_eq_true, false_and, true_and, false_or, Nat.odd_iff]
      omega

end IndexTheory.SphericalCotangentDefect

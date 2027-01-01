/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralCyclicProduct
import Mathlib.Data.PNat.Defs

/-! # Selection of a normalized tetrahedral cyclic-product presentation -/

namespace IndexTheory.SphericalCotangentDefect

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

/-- Every free effective full product admits a positive coprime normalized parameter,
with both actual-action transport equations. The caller need not choose that parameter. -/
theorem exists_tetrahedralCyclicProduct_normalization (n : ℕ) [NeZero n]
    (hfree : ∀ g : TetrahedralCyclicEffective n ⊤, ∀ x : S3,
      tetrahedralCyclicAction n ⊤ g (x : E4) = x → g = 1) :
    ∃ m : ℕ+, (m : ℕ).Coprime (Fintype.card BinaryTetrahedral.Group) ∧
      (n = (m : ℕ) ∨ n = 2 * (m : ℕ)) ∧
      ∃ e : TetrahedralCyclicEffective n ⊤ ≃*
          Multiplicative (ZMod (m : ℕ)) × BinaryTetrahedral.Group,
        (∀ g, circleProductAction (m : ℕ) BinaryTetrahedral.representation (e g) =
          tetrahedralCyclicAction n ⊤ g) ∧
        (∀ g, tetrahedralCyclicAction n ⊤ (e.symm g) =
          circleProductAction (m : ℕ) BinaryTetrahedral.representation g) := by
  obtain ⟨h3, h4⟩ := (tetrahedralCyclicProduct_free_iff n).mp hfree
  have hex : ∃ m : ℕ+, Odd (m : ℕ) ∧ ¬ 3 ∣ (m : ℕ) ∧
      (n = (m : ℕ) ∨ n = 2 * (m : ℕ)) := by
    by_cases hn : Odd n
    · exact ⟨⟨n, NeZero.pos n⟩, hn, h3, Or.inl rfl⟩
    · obtain ⟨m, hm⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn)
      have hmpos : 0 < m := by have h := NeZero.pos n; omega
      have hmodd : Odd m := Nat.not_even_iff_odd.mp (by
        intro he
        obtain ⟨k, hk⟩ := even_iff_two_dvd.mp he
        exact h4 ⟨k, by omega⟩)
      have hm3 : ¬ 3 ∣ m := by
        intro hd
        apply h3
        rw [hm]
        exact dvd_mul_of_dvd_right hd 2
      exact ⟨⟨m, hmpos⟩, hmodd, hm3, Or.inr hm⟩
  obtain ⟨m, hm, hm3, hn⟩ := hex
  have hcop : (m : ℕ).Coprime (Fintype.card BinaryTetrahedral.Group) := by
    rw [BinaryTetrahedral.card]
    have hc3 : (m : ℕ).Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hm3).symm
    simpa using (hm.coprime_two_right.pow_right 3).mul_right hc3
  exact ⟨m, hcop, hn, exists_tetrahedralCyclicProduct_equiv n m hcop hn⟩

end IndexTheory.SphericalCotangentDefect

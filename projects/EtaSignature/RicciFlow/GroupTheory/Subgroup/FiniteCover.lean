/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Sums over subgroup covers with a common intersection -/

namespace Subgroup

variable {G I A : Type*} [Group G] [Fintype G] [Fintype I] [AddCommMonoid A]

open scoped Classical in
private theorem sum_subgroup_eq_indicator (H : Subgroup G) (f : G → A) :
    ∑ x : H, f x = ∑ x : G, if x ∈ H then f x else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

open scoped Classical in
private theorem sum_common_intersection (H : I → Subgroup G) (K : Subgroup G)
    (hK : ∀ i, K ≤ H i)
    (hinter : ∀ i j, i ≠ j → H i ⊓ H j = K)
    (hcover : ∀ x : G, ∃ i, x ∈ H i) (f : G → A) :
    ∑ i, ∑ x : H i, f x = (∑ x : G, f x) +
      (Fintype.card I - 1) • ∑ x : K, f x := by
  classical
  obtain ⟨i₀, _⟩ := hcover 1
  have : Nonempty I := ⟨i₀⟩
  have hcard : 1 ≤ Fintype.card I := Fintype.card_pos
  have hpoint (x : G) : (∑ i, if x ∈ H i then f x else 0) =
      f x + (Fintype.card I - 1) • (if x ∈ K then f x else 0) := by
    by_cases hx : x ∈ K
    · simp only [ite_eq_left hx, ite_eq_left (hK _ hx), Finset.sum_const, Finset.card_univ]
      calc
        _ = (1 + (Fintype.card I - 1)) • f x := by rw [Nat.add_sub_of_le hcard]
        _ = _ := by rw [add_nsmul, one_nsmul]
    · obtain ⟨i, hi⟩ := hcover x
      have unique (j : I) (hj : x ∈ H j) : j = i := by
        by_contra hne
        apply hx
        rw [← hinter j i hne]
        exact ⟨hj, hi⟩
      have he (j : I) : (x ∈ H j) ↔ j = i :=
        ⟨unique j, fun h => h ▸ hi⟩
      simp only [he, ite_eq_right hx, nsmul_zero, add_zero]
      simp
  simp_rw [sum_subgroup_eq_indicator]
  rw [Finset.sum_comm]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_nsmul]

private theorem sum_guard_one [DecidableEq G] (f : G → A) :
    (∑ x : G, if x = 1 then 0 else f x) = ∑ x ∈ Finset.univ.erase 1, f x := by
  classical
  rw [← Finset.sum_erase Finset.univ
    (f := fun x : G => if x = 1 then 0 else f x) (a := 1) (by simp)]
  apply Finset.sum_congr rfl
  intro x hx
  exact ite_eq_right (Finset.ne_of_mem_erase hx)

open scoped Classical in
/-- A finite subgroup cover with one common pairwise intersection counts each
nonidentity element in that intersection once for every covering subgroup. -/
theorem sum_erase_one_common_intersection (H : I → Subgroup G) (K : Subgroup G)
    (hK : ∀ i, K ≤ H i)
    (hinter : ∀ i j, i ≠ j → H i ⊓ H j = K)
    (hcover : ∀ x : G, ∃ i, x ∈ H i) (f : G → A) :
    (∑ i, ∑ x ∈ (Finset.univ.erase 1 : Finset (H i)), f x) =
      (∑ x ∈ (Finset.univ.erase 1 : Finset G), f x) +
        (Fintype.card I - 1) • ∑ x ∈ (Finset.univ.erase 1 : Finset K), f x := by
  classical
  have h := sum_common_intersection H K hK hinter hcover
    (fun x => if x = 1 then 0 else f x)
  have hcoe (L : Subgroup G) (x : L) : ((x : G) = 1) ↔ x = 1 := by
    exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
  have hsub (L : Subgroup G) :
      (∑ x : L, if (x : G) = 1 then 0 else f x) =
        ∑ x ∈ (Finset.univ.erase 1 : Finset L), f x := by
    calc
      _ = ∑ x : L, if x = 1 then 0 else f x := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x = 1
        · subst x
          simp
        · have hx' : (x : G) ≠ 1 := fun h => hx ((hcoe L x).mp h)
          simp [hx, hx']
      _ = _ := sum_guard_one (G := L) (fun x : L => f x)
  simpa only [hsub, sum_guard_one] using h

open scoped Classical in
/-- The subtraction form of the common-intersection cover identity. -/
theorem sum_erase_one_eq_sum_cover_sub {B : Type*} [AddCommGroup B]
    (H : I → Subgroup G) (K : Subgroup G)
    (hK : ∀ i, K ≤ H i)
    (hinter : ∀ i j, i ≠ j → H i ⊓ H j = K)
    (hcover : ∀ x : G, ∃ i, x ∈ H i) (f : G → B) :
    (∑ x ∈ (Finset.univ.erase 1 : Finset G), f x) =
      (∑ i, ∑ x ∈ (Finset.univ.erase 1 : Finset (H i)), f x) -
        (Fintype.card I - 1) • ∑ x ∈ (Finset.univ.erase 1 : Finset K), f x := by
  exact eq_sub_iff_add_eq.mpr
    (sum_erase_one_common_intersection H K hK hinter hcover f).symm

end Subgroup

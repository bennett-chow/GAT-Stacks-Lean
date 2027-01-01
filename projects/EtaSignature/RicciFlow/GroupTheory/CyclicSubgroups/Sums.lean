/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.CyclicSubgroups.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Divisor partitions and Möbius inversion of finite group sums

These proof-side sums omit the identity at every order, so the order-one
contribution is zero. `orderOf` is used only here in noncomputable mathematical
sums, never in the executable subgroup enumeration or rational evaluator.
-/

namespace FiniteCyclicSubgroups

open scoped ArithmeticFunction.Moebius

variable {G R : Type*} [Group G] [Fintype G]

/-- Contribution of nonidentity elements of exact order `n`. -/
noncomputable def orderSum [AddCommMonoid R] (f : G → R) (n : ℕ) : R := by
  classical
  exact ∑ x ∈ (Finset.univ.erase 1).filter (fun x => orderOf x = n), f x

/-- Contribution of nonidentity elements whose orders divide `n`. -/
noncomputable def orderDividingSum [AddCommMonoid R] (f : G → R) (n : ℕ) : R := by
  classical
  exact ∑ x ∈ (Finset.univ.erase 1).filter (fun x => orderOf x ∣ n), f x

@[simp]
theorem orderSum_one [AddCommMonoid R] (f : G → R) : orderSum f 1 = 0 := by
  classical
  simp [orderSum, Finset.sum_filter]

@[simp]
theorem orderDividingSum_one [AddCommMonoid R] (f : G → R) : orderDividingSum f 1 = 0 := by
  classical
  simp [orderDividingSum, Finset.sum_filter]

/-- Partition by element order, for any finite group and positive modulus. -/
theorem sum_orderSum_divisors [AddCommMonoid R] (f : G → R) {n : ℕ} (hn : n ≠ 0) :
    ∑ e ∈ n.divisors, orderSum f e = orderDividingSum f n := by
  classical
  simp only [orderSum, orderDividingSum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [Nat.mem_divisors, hn]

/-- In a finite cyclic group the order-divisibility sum is the sum over the actual subgroup. -/
theorem orderDividingSum_eq_sum_subgroup [AddCommMonoid R] [IsCyclic G]
    (K : Subgroup G) [Fintype K] [DecidableEq K] (f : G → R) :
    orderDividingSum f (Nat.card K) = ∑ x ∈ Finset.univ.erase (1 : K), f (x : G) := by
  classical
  symm
  unfold orderDividingSum
  apply Finset.sum_bij (fun (x : K) _ => (x : G))
  · intro x hx
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_erase.mpr ⟨fun hxone =>
        (Finset.ne_of_mem_erase hx) (Subtype.ext hxone), Finset.mem_univ _⟩
    · exact (mem_subgroup_iff_orderOf_dvd K x).mp x.property
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro x hx
    obtain ⟨hx₁, hxK⟩ := Finset.mem_filter.mp hx
    have hxK' := (mem_subgroup_iff_orderOf_dvd K x).mpr hxK
    refine ⟨⟨x, hxK'⟩, ?_, rfl⟩
    simpa only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
      Subtype.ext_iff, Subgroup.coe_one] using hx₁
  · intro x _
    rfl

theorem orderOf_eq_card_iff_zpowers_eq_top {G : Type*} [Group G] [Finite G] (x : G) :
    orderOf x = Nat.card G ↔ Subgroup.zpowers x = ⊤ := by
  rw [← Nat.card_zpowers, Subgroup.card_eq_iff_eq_top]

open scoped Classical in
/-- The full-order sum is exactly the generator sum, always excluding the identity. -/
theorem orderSum_card_eq_sum_generators [AddCommMonoid R] (f : G → R) :
    orderSum f (Nat.card G) =
      ∑ x ∈ (Finset.univ.erase 1).filter (fun x => Subgroup.zpowers x = ⊤), f x := by
  simp only [orderSum, orderOf_eq_card_iff_zpowers_eq_top]

/-- In a cyclic group, exact order `|K|` can be computed inside the actual subgroup `K`. -/
theorem orderSum_eq_orderSum_subgroup [AddCommMonoid R] [IsCyclic G]
    (K : Subgroup G) [Fintype K] (f : G → R) :
    orderSum f (Nat.card K) = orderSum (fun x : K => f (x : G)) (Nat.card K) := by
  classical
  symm
  unfold orderSum
  apply Finset.sum_bij (fun (x : K) _ => (x : G))
  · intro x hx
    obtain ⟨hx₁, hxord⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · have hxne : x ≠ 1 := by
        simpa only [Finset.mem_erase, Finset.mem_univ, and_true] using hx₁
      exact Finset.mem_erase.mpr ⟨fun hxone => hxne (Subtype.ext hxone), Finset.mem_univ _⟩
    · exact (Subgroup.orderOf_coe x).trans hxord
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro x hx
    obtain ⟨hx₁, hxord⟩ := Finset.mem_filter.mp hx
    have hxK : x ∈ K := (mem_subgroup_iff_orderOf_dvd K x).mpr (hxord ▸ dvd_refl _)
    refine ⟨⟨x, hxK⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · simpa only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
        Subtype.ext_iff, Subgroup.coe_one] using hx₁
    · exact (Subgroup.orderOf_coe (H := K) ⟨x, hxK⟩).symm.trans hxord
  · intro x _
    rfl

/-- Möbius inversion restricted to the divisors of `d`. The input equations are
ordinary partition sums; application-specific finite formulas are proved separately. -/
theorem orderSum_eq_moebius [NonAssocRing R] (f : G → R) {d : ℕ} (hd : 0 < d) :
    orderSum f d = ∑ e ∈ d.divisors, (μ (d / e) : R) * orderDividingSum f e := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f := orderSum f) (g := orderDividingSum f) {e | e ∣ d}
    (fun _ _ hmn hnd => hmn.trans hnd)).mp
      (fun n hn _ => sum_orderSum_divisors f (Nat.ne_of_gt hn)) d hd (dvd_refl d)
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (μ a : R) * orderDividingSum f b)] at h
  exact h.symm

end FiniteCyclicSubgroups

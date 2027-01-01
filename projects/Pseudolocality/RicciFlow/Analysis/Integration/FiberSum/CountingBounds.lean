/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.FiniteBranchSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Set.Card

/-! # Bound actual weighted fiber sums by counting preimages -/
set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Analysis.Integration

/-- A weight bounded above on its finite fiber support is controlled by the
actual number of contributing preimages. -/
theorem ofReal_fiber_sum_le_count
    {X Y : Type*} (F : X → Y) (f : X → ℝ) (y : Y) {K : Set X} {C : ℝ}
    (hfinite : (K ∩ F ⁻¹' {y}).Finite)
    (hsupport : ∀ x, F x = y → f x ≠ 0 → x ∈ K)
    (hbound : ∀ x ∈ K, F x = y → f x ≤ C) :
    ENNReal.ofReal (∑' x : F ⁻¹' {y}, f x) ≤
      (K ∩ F ⁻¹' {y}).encard.toENNReal * ENNReal.ofReal C := by
  classical
  let ι := K ∩ F ⁻¹' {y}
  let : Fintype ι := hfinite.fintype
  have he : (∑' x : F ⁻¹' {y}, f x) = ∑ x : ι, f x :=
    RicciFlow.Analysis.Manifold.fiber_sum_eq_finite_sum F f y Subtype.val
      (fun x => x.property.2) Subtype.val_injective
      (fun x hx hfx => ⟨⟨x, hsupport x hx hfx, hx⟩, rfl⟩)
  have hs : (∑' x : F ⁻¹' {y}, f x) ≤ (Fintype.card ι : ℝ) * C := by
    rw [he]
    exact (Finset.sum_le_sum (s := Finset.univ)
      (fun (x : ι) _ => hbound x x.property.1 x.property.2)).trans_eq
      (by simp)
  have hh := ENNReal.ofReal_le_ofReal hs
  simpa only [Set.encard, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using hh

/-- A nonnegative summable weight at least one on a finite subfiber dominates
its actual counting multiplicity. -/
theorem count_le_ofReal_fiber_sum
    {X Y : Type*} (F : X → Y) (f : X → ℝ) (y : Y) {K : Set X}
    (hfinite : (K ∩ F ⁻¹' {y}).Finite)
    (hsum : Summable (fun x : F ⁻¹' {y} => f x))
    (hnonneg : ∀ x, F x = y → 0 ≤ f x)
    (hone : ∀ x ∈ K, F x = y → 1 ≤ f x) :
    (K ∩ F ⁻¹' {y}).encard.toENNReal ≤ ENNReal.ofReal (∑' x : F ⁻¹' {y}, f x) := by
  classical
  let ι := K ∩ F ⁻¹' {y}
  let : Fintype ι := hfinite.fintype
  let e : ι → F ⁻¹' {y} := fun x => ⟨x, x.property.2⟩
  have hinj : Function.Injective e := fun x z h =>
    Subtype.ext (congrArg (fun w : F ⁻¹' {y} => (w : X)) h)
  have hs : (∑' _ : ι, (1 : ℝ)) ≤ ∑' x : F ⁻¹' {y}, f x :=
    Summable.tsum_le_tsum_of_inj e hinj (fun x _ => hnonneg x x.property)
      (fun x => hone x x.property.1 x.property.2) (hasSum_fintype _).summable hsum
  have hh := ENNReal.ofReal_le_ofReal hs
  simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ENNReal.ofReal_natCast, Set.encard, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe] using hh

end RicciFlow.Analysis.Integration

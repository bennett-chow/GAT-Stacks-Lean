/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.Ring

/-! # Testing a scalar on one finite ideal

In a projective birational model the forms of fixed degree are a fractional
ideal after a generic trivialization. Clear their common denominator. Given
a nonzero form b in this ideal, solve z xᵢ = b yᵢ for its generators xᵢ.
Artin–Rees makes one sufficiently accurate solution enough to detect the
residue of z. The order is independent of z and the approximate yᵢ.
-/

namespace MMPCheck

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- The exact kernel has the same image modulo I as the kernel modulo I^k
for one sufficiently high power, with the lift taken in the ambient module. -/
theorem correct_linear_system {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (I : Ideal R) (D : M →ₗ[R] N) :
    ∃ k : ℕ, 0 < k ∧ ∀ x : M, D x ∈ I ^ k • (⊤ : Submodule R N) →
      ∃ y : M, D y = 0 ∧ x - y ∈ I • (⊤ : Submodule R M) := by
  obtain ⟨d, hd⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range D)
  refine ⟨d + 1, Nat.succ_pos _, fun x hx => ?_⟩
  have hh : D x ∈ I ^ (d + 1) • (⊤ : Submodule R N) ⊓ LinearMap.range D :=
    ⟨hx, x, rfl⟩
  rw [hd _ (Nat.le_succ _), show d.succ - d = 1 by omega, pow_one] at hh
  have him : D x ∈ (I • (⊤ : Submodule R M)).map D := by
    rw [Submodule.map_smul'', Submodule.map_top]
    exact (smul_mono_right I inf_le_right :
      I • (I ^ d • ⊤ ⊓ D.range) ≤ I • D.range) hh
  obtain ⟨u, hu, he⟩ := him
  exact ⟨x - u, by rw [map_sub, he, sub_self], by simpa using hu⟩

omit [IsNoetherianRing R] in
private theorem tuple_mem_smul {ι : Type*} [Finite ι] (I : Ideal R) (w : ι → R)
    (hw : ∀ i, w i ∈ I) : w ∈ I • (⊤ : Submodule R (ι → R)) := by
  classical
  let := Fintype.ofFinite ι
  let e (i : ι) : ι → R := fun j => if j = i then 1 else 0
  have eq : (∑ i, w i • e i) = w := by
    ext j
    simp [Finset.sum_apply, e, mul_ite]
  rw [← eq]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem_smul (hw i) (Submodule.mem_top))

variable [IsDomain R] [IsIntegrallyClosed R]

/-- A rational scalar preserving a finite nonzero ideal lies in the base ring. -/
theorem scalar_of_preserves (J : Ideal R) {b z : R} (hb : b ≠ 0) (hbJ : b ∈ J)
    (h : ∀ x ∈ J, ∃ y ∈ J, z * x = b * y) : ∃ c : R, z = b * c := by
  let K := FractionRing R
  let f := algebraMap R K
  let M := Submodule.map (Algebra.linearMap R K) J
  have hb' : f b ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hb
  have hn : M ≠ ⊥ := (Submodule.ne_bot_iff M).mpr ⟨_, ⟨b, hbJ, rfl⟩, hb'⟩
  have hf : M.FG := Submodule.FG.map _ (IsNoetherian.noetherian J)
  have hs : ∀ u ∈ M, (f z / f b) • u ∈ M := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := h x hx
    refine ⟨y, hy, ?_⟩
    change f y = f z / f b * f x
    rw [div_mul_eq_mul_div, ← map_mul, he, map_mul, mul_comm (f b), mul_div_cancel_right₀ _ hb']
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (isIntegral_of_smul_mem_submodule M hn hf _ hs)
  refine ⟨c, IsFractionRing.injective R K ?_⟩
  change f z = f (b * c)
  rw [map_mul, show f c = _ from hc, mul_comm, div_mul_cancel₀ _ hb']

/-- One finite system suffices. In the projective application J is the
degree-d ideal and b is the d-th power of a chosen linear form. -/
theorem scalar_test (I J : Ideal R) {b : R} (hb : b ≠ 0) (hbJ : b ∈ J) :
    ∃ k : ℕ, 0 < k ∧ ∀ z ∈ J, (∀ x ∈ J, ∃ y ∈ J, z * x - b * y ∈ I ^ k) →
      ∃ c : R, z - b * c ∈ I * J := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J
  have gen (i : ↥s) : i.val ∈ J := hs ▸ Submodule.subset_span i.property
  let D : (J × (↥s → J)) →ₗ[R] (↥s → R) :=
    { toFun := fun t i => t.1.val * i.val - b * (t.2 i).val
      map_add' := by intros; ext; simp; ring
      map_smul' := by intros; ext; simp; ring }
  obtain ⟨k, hk, lift⟩ := correct_linear_system I D
  refine ⟨k, hk, fun z hz sol => ?_⟩
  choose y hy he using fun i : ↥s => sol i.val (gen i)
  let t : J × (↥s → J) := (⟨z, hz⟩, fun i => ⟨y i, hy i⟩)
  obtain ⟨w, hw, ht⟩ := lift t (tuple_mem_smul _ _ he)
  have exactSol : ∀ x ∈ J, ∃ u ∈ J, w.1.val * x = b * u := by
    intro x hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      exact ⟨_, (w.2 ⟨x, hx⟩).property, sub_eq_zero.mp (congrFun hw ⟨x, hx⟩)⟩
    | zero => exact ⟨0, J.zero_mem, by simp⟩
    | add x y _ _ hi hj =>
      obtain ⟨u, hu, eu⟩ := hi
      obtain ⟨v, hv, ev⟩ := hj
      exact ⟨_, J.add_mem hu hv, by rw [mul_add, mul_add, eu, ev]⟩
    | smul r x _ ih =>
      obtain ⟨u, hu, eu⟩ := ih
      exact ⟨_, J.smul_mem r hu, by simp only [smul_eq_mul, mul_left_comm _ r, eu]⟩
  obtain ⟨c, hc⟩ := scalar_of_preserves J hb hbJ exactSol
  refine ⟨c, ?_⟩
  rw [← hc]
  change (t - w).1.val ∈ I * J
  exact Submodule.smul_induction_on ht
    (fun r hr a _ => Ideal.mul_mem_mul hr a.1.property)
    (fun _ _ hi hj => (I * J).add_mem hi hj)

end MMPCheck

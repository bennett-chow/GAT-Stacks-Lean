/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted input comparison for the incoming resolution.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Tactic.Choose

/-! # Extend the actual equations of the incident exceptional divisors -/

noncomputable section
open IsLocalRing

namespace MMPCheck.Projective

/-- Extend an independent family without changing any of its vectors. -/
theorem complete_parameters {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n : ℕ} (hn : Module.finrank K V = n)
    {v : ι → V} (hv : LinearIndependent K v) :
    ∃ b : Module.Basis (Fin n) K V, Set.range v ⊆ Set.range b := by
  let B := Module.Basis.extend hv.linearIndepOn_id
  let := B.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 K V)
  let e := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis B).symm.trans hn)
  refine ⟨B.reindex e, ?_⟩
  rw [Module.Basis.range_reindex]
  exact (Module.Basis.range_extend hv.linearIndepOn_id).symm ▸
    Module.Basis.subset_extend hv.linearIndepOn_id

/-- Nakayama in precisely the form needed by nativeDiscPointDivisorParameters. -/
theorem cotangent_parameters {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {n : ℕ} (t : Fin n → maximalIdeal R)
    (ht : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' Set.range t) = ⊤) :
    maximalIdeal R = Ideal.span (Set.range fun j => (t j : R)) := by
  have h : Submodule.span R (Set.range t) = ⊤ := CotangentSpace.span_image_eq_top_iff.mp ht
  have he := congrArg (Submodule.map (maximalIdeal R).subtype) h
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype,
    Submodule.coe_subtype, ← Set.range_comp] at he
  exact he.symm

/-- The chosen lifts at the prescribed indices are the original local equations.
Equality only modulo the square of the maximal ideal would lose the principal ideals. -/
theorem parameters_preserving_equations {R ι : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {n : ℕ}
    (hn : Module.finrank (ResidueField R) (CotangentSpace R) = n)
    (a : ι → maximalIdeal R)
    (ha : LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent (a i))) :
    ∃ (t : Fin n → R) (k : ι → Fin n),
      maximalIdeal R = Ideal.span (Set.range t) ∧ Function.Injective k ∧
      ∀ i, t (k i) = (a i : R) := by
  classical
  let q := (maximalIdeal R).toCotangent
  obtain ⟨b, hb⟩ := complete_parameters hn ha
  have hk (i : ι) : ∃ j, b j = q (a i) := hb ⟨i, rfl⟩
  choose k hk' using hk
  have hi : Function.Injective k := by
    intro i j e
    exact ha.injective ((hk' i).symm.trans ((congrArg b e).trans (hk' j)))
  have hl (j : Fin n) : ∃ t : maximalIdeal R, q t = b j ∧ ∀ i, k i = j → t = a i := by
    by_cases h : ∃ i, k i = j
    · obtain ⟨i, rfl⟩ := h
      exact ⟨a i, (hk' i).symm, fun l e => congrArg a (hi e).symm⟩
    obtain ⟨t, ht⟩ := (maximalIdeal R).toCotangent_surjective (b j)
    exact ⟨t, ht, fun i e => (h ⟨i, e⟩).elim⟩
  choose t hq ht using hl
  refine ⟨fun j => (t j : R), k, cotangent_parameters t ?_, hi, ?_⟩
  · have e : q ∘ t = b := funext hq
    change Submodule.span (ResidueField R) (q '' Set.range t) = ⊤
    rw [← Set.range_comp, e, b.span_eq]
  · exact fun i => congrArg Subtype.val (ht (k i) i rfl)

end MMPCheck.Projective
end

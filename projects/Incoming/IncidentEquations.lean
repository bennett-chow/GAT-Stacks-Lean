/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu local resolution criteria.
-/
import LocalKltInputs

/-! # From local products to the incident exceptional components -/

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
namespace MMPCheck.Projective

variable {M X : Scheme.{0}} {p : M ⟶ X}

/-- A generization of an exceptional generic point which is still
exceptional must be that point. -/
private theorem maximal_component (i : ExceptionalIndex p) (y : M)
    (hy : y ∈ exceptionalSet p) (hs : y ⤳ exceptionalPrime p i) :
    y = exceptionalPrime p i := by
  let u : exceptionalSet p := ⟨y, hy⟩
  have sp : u ⤳ i.val := (subtype_specializes_iff _ _).mpr hs
  have sub : closure {u} ⊆ closure {i.val} :=
    i.property.2 isIrreducible_singleton.closure (specializes_iff_closure_subset.mp sp)
  exact congrArg Subtype.val (sp.antisymm (specializes_iff_closure_subset.mpr sub)).eq

private theorem factor_at {x : M} {r : ℕ}
    (t : Fin r → maximalIdeal (M.presheaf.stalk x))
    (hp : ∀ i, (Ideal.span {(t i : M.presheaf.stalk x)}).IsPrime)
    (support : ∀ q : Spec (M.presheaf.stalk x), M.fromSpecStalk x q ∈ exceptionalSet p ↔
      ∏ i, (t i : M.presheaf.stalk x) ∈ q.asIdeal)
    (i : ExceptionalIndex p) (hi : exceptionalPrime p i ⤳ x) :
    ∃ j, Ideal.comap (M.presheaf.stalkSpecializes hi).hom
      (maximalIdeal (M.presheaf.stalk (exceptionalPrime p i))) =
      Ideal.span {(t j : M.presheaf.stalk x)} := by
  let R := M.presheaf.stalk x
  let q : Spec R := Spec.map (M.presheaf.stalkSpecializes hi)
    (closedPoint (M.presheaf.stalk (exceptionalPrime p i)))
  have hq : M.fromSpecStalk x q = exceptionalPrime p i := by
    have ht := Scheme.fromSpecStalk_closedPoint (x := exceptionalPrime p i)
    rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk hi] at ht
    exact ht
  have : q.asIdeal.IsPrime := q.isPrime
  have mem := (support q).mp (hq.symm ▸ i.val.property)
  obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp mem
  let u : Spec R := ⟨Ideal.span {(t j : R)}, hp j⟩
  have : u.asIdeal.IsPrime := u.isPrime
  have spec : u ⤳ q :=
    (PrimeSpectrum.le_iff_specializes u q).mp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hj))
  have hu : M.fromSpecStalk x u ∈ exceptionalSet p :=
    (support u).mpr (Ideal.IsPrime.prod_mem_iff.mpr
      ⟨j, Finset.mem_univ j, Ideal.subset_span (Set.mem_singleton _)⟩)
  have eq : u = q := by
    apply (M.fromSpecStalk x).isEmbedding.injective
    rw [hq]
    apply maximal_component i _ hu
    rw [← hq]
    exact spec.map (M.fromSpecStalk x).continuous
  exact ⟨j, congrArg PrimeSpectrum.asIdeal eq.symm⟩

/-- Choose one actual factor for each incident component. The choices
are injective, even if the presentation did not supply an enumeration. -/
theorem incident_equations : IncidentEquations := by
  intro M X p data x hx
  obtain ⟨r, t, independent, hp, support⟩ := data x hx
  let z := exceptionalPrime p
  let ι := {i // z i ⤳ x}
  have each (i : ι) := factor_at t hp support i.val i.property
  choose j hj using each
  have inj : Function.Injective j := by
    intro i k eq
    let point (l : ι) : Spec (M.presheaf.stalk x) :=
      Spec.map (M.presheaf.stalkSpecializes l.property) (closedPoint (M.presheaf.stalk (z l.val)))
    have image (l : ι) : M.fromSpecStalk x (point l) = z l.val := by
      have ht := Scheme.fromSpecStalk_closedPoint (x := z l.val)
      rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk l.property] at ht
      exact ht
    have same : point i = point k := by
      apply PrimeSpectrum.ext
      exact (hj i).trans (eq.symm ▸ (hj k).symm)
    apply Subtype.ext
    apply exceptional_injective p
    exact (image i).symm.trans ((congrArg (M.fromSpecStalk x) same).trans (image k))
  exact ⟨fun i => t (j i), independent.comp j inj, fun i hi => hj ⟨i, hi⟩⟩

end MMPCheck.Projective
end

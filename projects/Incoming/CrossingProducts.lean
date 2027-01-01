/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu local resolution criteria.
-/
import IncidentEquations
import LocalKlt
import ResolutionPrimes

/-! # Recovering the product from the prescribed exceptional support -/

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing
namespace MMPCheck.Projective

variable {M X : Scheme.{0}} [IsLocallyNoetherian M] [CompactSpace M]

/-- Over a Noetherian model the indexed crossing condition gives exactly
the local products of transverse integral equations on the stalk spectra. -/
theorem prime_products_iff (p : M ⟶ X) : PrimeCrossingProducts p ↔ ExceptionalCrossings p := by
  classical
  refine ⟨incident_equations p, ?_⟩
  intro h x hx
  obtain ⟨t, li, cut⟩ := h x hx
  let R := M.presheaf.stalk x
  let z := exceptionalPrime p
  let ι := {i // z i ⤳ x}
  let : Fintype (ExceptionalIndex p) := exceptionalFintype p
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let P (i : ι) : Spec R := Spec.map (M.presheaf.stalkSpecializes i.property)
    (closedPoint (M.presheaf.stalk (z i.val)))
  have image (i : ι) : M.fromSpecStalk x (P i) = z i.val := by
    have ht := Scheme.fromSpecStalk_closedPoint (x := z i.val)
    rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk i.property] at ht
    exact ht
  have eq (i : ι) : (P i).asIdeal = Ideal.span {(t i : R)} := cut _ _
  refine ⟨_, fun a => t (e a), li.comp e e.injective, fun a => ?_, fun q => ?_⟩
  · rw [← eq]
    exact (P (e a)).isPrime
  have : q.asIdeal.IsPrime := q.isPrime
  have link (i : ι) : z i.val ⤳ M.fromSpecStalk x q ↔ (t i : R) ∈ q.asIdeal := by
    rw [← image i, (M.fromSpecStalk x).isEmbedding.isInducing.specializes_iff]
    refine (PrimeSpectrum.le_iff_specializes (P i) q).symm.trans ?_
    change (P i).asIdeal ≤ q.asIdeal ↔ _
    rw [eq, Ideal.span_le, Set.singleton_subset_iff]
    rfl
  rw [exceptional_iff, Ideal.IsPrime.prod_mem_iff]
  constructor
  · rintro ⟨i, hi⟩
    have below : M.fromSpecStalk x q ⤳ x := by
      have r : Set.range (M.fromSpecStalk x) = {y : M | y ⤳ x} := Scheme.range_fromSpecStalk
      exact (Set.ext_iff.mp r _).mp ⟨q, rfl⟩
    let k : ι := ⟨i, hi.trans below⟩
    refine ⟨e.symm k, Finset.mem_univ _, ?_⟩
    change (t (e (e.symm k)) : R) ∈ q.asIdeal
    rw [e.apply_symm_apply]
    exact (link k).mp hi
  rintro ⟨a, _, ha⟩
  exact ⟨(e a).val, (link (e a)).mpr ha⟩

variable [IsIntegral M] [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]

/-- The order criterion at the exact field map returned by the incoming
application. The same local products give the required codimensions. -/
theorem local_resolution (p : M ⟶ X) (s : X ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType s] [AlgebraicGeometry.Smooth (p ≫ s)] (n : ℕ)
    (hd : Order.krullDim X = ↑(n + 2 : ℕ))
    (ho : ∃ O : X.Opens, Nonempty O ∧ IsIso (p ∣_ O))
    (products : PrimeCrossingProducts p) :
    let z := exceptionalPrime p
    letI := exceptionalFintype p
    ExceptionalCrossings p ∧ (∀ i, Order.coheight (z i) = 1) ∧
    (∃! e : X.functionField ≃+* M.functionField, respects_stalks p e) ∧
    ∀ (_ : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
      (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e)
      (α : ExceptionalIndex p → ℝ),
      letI : Algebra ℂ X.functionField :=
        ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
      (∃ (Q : Module.Basis (Fin (n + 2)) X.functionField (KaehlerDifferential ℂ X.functionField))
        (a : ℕ), IntegerOrders p s z α e Q a) ↔
      (∃ (Q : Module.Basis (Fin (n + 2)) X.functionField (KaehlerDifferential ℂ X.functionField))
        (a : ℕ), ResolutionDiscrepancies p s z α e he Q a) := by
  intro z
  let := exceptionalFintype p
  have hc := incident_equations p products
  have res := (smooth_resolution_iff p (p ≫ s) s rfl ho n hd).mp hc
  obtain ⟨_, _, hz, _⟩ := crossing_resolution p (p ≫ s) s rfl z n hd res
  have height (i) := (hz i).1
  refine ⟨hc, height, resolution_field res, fun hn e he α => ?_⟩
  exact exists_congr fun Q => exists_congr fun a =>
    local_klt p s z (n + 2) (n + 2) res height hn e he Q a α

end MMPCheck.Projective
end

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointevaluation


/-! # The actual isomorphism open of the resolution -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

/-- The inverse image on complex points of the isomorphism open, taken with its
open interior until continuity of the point assignment has been proved. -/
def nativeDiscPointDomain {M X : Scheme.{0}} (p : M ⟶ X) {Y : Type*}
    [TopologicalSpace Y] (m : Y → M) : TopologicalSpace.Opens Y :=
  ⟨interior {y | ∃ U : X.Opens, p (m y) ∈ U ∧ IsIso (p ∣_ U)}, isOpen_interior⟩

/-- The complement of the exceptional primes has a closed point. Its inverse image
is the entire isomorphism locus, with no claim about the rest of the regular locus. -/
def nativeDiscMarkingPointdomainContract : Prop :=
  ∀ {M X : Scheme.{0}} [IsIntegral M] [JacobsonSpace M] (p : M ⟶ X)
    {Y : Type*} [TopologicalSpace Y] (m : Y → M),
    Continuous m → (∀ t : M, IsClosed {t} → t ∈ Set.range m) →
    ∀ {δ : Type*} [Finite δ] (D₀ : δ → M.Opens) (z : δ → M),
    (∀ i, Order.coheight (z i) = 1 ∧ (D₀ i : Set M) = (closure {z i})ᶜ) →
    (∀ t : M, (∀ i, t ∈ D₀ i) ↔ ∃ U : X.Opens, p t ∈ U ∧ IsIso (p ∣_ U)) →
    let Ω := nativeDiscPointDomain p m
    Nonempty Ω ∧ (∃ O : X.Opens, Nonempty O ∧ IsIso (p ∣_ O)) ∧
      (∀ y, y ∈ Ω ↔ ∃ U : X.Opens, p (m y) ∈ U ∧ IsIso (p ∣_ U)) ∧
      ∀ y, y ∈ Ω ↔ ∀ i, m y ∈ D₀ i

/-- Every exceptional prime misses the generic point. A closed point of their common
complement is represented by an actual complex point of the model. -/
theorem native_disc_marking_pointdomain : nativeDiscMarkingPointdomainContract := by
  intro M X _ _ p Y _ m hm hc δ _ D₀ z hd hD Ω
  let V : Set M := ⋂ i, (D₀ i : Set M)
  have hop : IsOpen V := isOpen_iInter_of_finite fun i => (D₀ i).isOpen
  have hg : genericPoint M ∈ V := by
    apply Set.mem_iInter.mpr
    intro i
    rw [(hd i).2, Set.mem_compl_iff, ← specializes_iff_mem_closure]
    intro hi
    have hmax : IsMax (z i) := by
      intro y _
      exact Scheme.le_iff_specializes.mpr (hi.trans (genericPoint_specializes y))
    exact one_ne_zero ((hd i).1.symm.trans (Order.coheight_eq_zero.mpr hmax))
  have he : {y | ∃ U : X.Opens, p (m y) ∈ U ∧ IsIso (p ∣_ U)} = m ⁻¹' V := by
    ext y
    exact (hD (m y)).symm.trans Set.mem_iInter.symm
  have ho (y : Y) : y ∈ Ω ↔ ∀ i, m y ∈ D₀ i := by
    change y ∈ interior {y | ∃ U : X.Opens, p (m y) ∈ U ∧ IsIso (p ∣_ U)} ↔ _
    rw [he, (hop.preimage hm).interior_eq]
    exact Set.mem_iInter
  obtain ⟨t, ht, ht'⟩ := nonempty_inter_closedPoints ⟨_, hg⟩ hop.isLocallyClosed
  obtain ⟨y, rfl⟩ := hc t ht'
  have hy := Set.mem_iInter.mp ht
  obtain ⟨O, hO, hi⟩ := (hD (m y)).mp hy
  exact ⟨⟨⟨y, (ho y).mpr hy⟩⟩, ⟨O, ⟨⟨_, hO⟩⟩, hi⟩, fun x => (ho x).trans (hD _), ho⟩

end DifferentialGeometry.PDE.RicciFlow
end

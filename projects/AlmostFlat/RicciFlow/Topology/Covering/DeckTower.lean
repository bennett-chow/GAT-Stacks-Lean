/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Covering.HomeomorphLift
import RicciFlow.Topology.Covering.LocalQuotient
import DifferentialGeometry.Topology.Covering.DeckGroup

/-! # The actual deck group of a tower over a regular cover

Composite deck maps descend uniquely to the given regular deck action. For
a simply connected first cover the descent homomorphism is surjective, and
the composite is a genuine quotient covering by its full deck group. No
splitting or coherent choice of lifts is assumed.
-/

noncomputable section
open Function DifferentialGeometry
namespace IsQuotientCoveringMap
variable {E X B Γ : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace B] [Group Γ] [MulAction Γ X]
  {p : E → X} {π : X → B}

private theorem existsUnique_deckProjection [PreconnectedSpace E]
    (hπ : IsQuotientCoveringMap π Γ) (hp : Continuous p) (x₀ : E)
    (d : coveringDeckGroup (π ∘ p)) :
    ∃! a : Γ, ∀ x, p (d • x) = a • p x := by
  let : ContinuousConstSMul Γ X := hπ.toContinuousConstSMul
  let : IsCancelSMul Γ X := hπ.isCancelSMul
  obtain ⟨a, ha⟩ := hπ.apply_eq_iff_mem_orbit.mp (coveringDeckGroup_map d x₀)
  have heq : (fun x => p (d • x)) = (fun x => a • p x) :=
    hπ.isCoveringMap.eq_of_comp_eq
      (hp.comp (continuous_const_smul d)) ((continuous_const_smul a).comp hp)
      (by
        funext x
        exact (coveringDeckGroup_map d x).trans (hπ.map_smul a).symm) x₀ ha.symm
  refine ⟨a, congrFun heq, ?_⟩
  intro b hb
  exact IsCancelSMul.right_cancel _ _ (p x₀) ((hb x₀).symm.trans (congrFun heq x₀))

/-- The actual descent of composite deck maps to a regular covering's deck
group. Its construction uses only connectedness of the upper space. -/
def deckProjection [PreconnectedSpace E] (hπ : IsQuotientCoveringMap π Γ)
    (hp : Continuous p) (x₀ : E) : coveringDeckGroup (π ∘ p) →* Γ where
  toFun d := (existsUnique_deckProjection hπ hp x₀ d).choose
  map_one' := by
    apply (existsUnique_deckProjection hπ hp x₀ 1).unique
    · exact (existsUnique_deckProjection hπ hp x₀ 1).choose_spec.1
    · intro x
      simp only [one_smul]
  map_mul' d e := by
    apply (existsUnique_deckProjection hπ hp x₀ (d * e)).unique
    · exact (existsUnique_deckProjection hπ hp x₀ (d * e)).choose_spec.1
    · intro x
      rw [mul_smul, (existsUnique_deckProjection hπ hp x₀ d).choose_spec.1,
        (existsUnique_deckProjection hπ hp x₀ e).choose_spec.1, mul_smul]

/-- Every composite deck map covers exactly its constructed descended action. -/
theorem deckProjection_apply [PreconnectedSpace E] (hπ : IsQuotientCoveringMap π Γ)
    (hp : Continuous p) (x₀ : E) (d : coveringDeckGroup (π ∘ p)) (x : E) :
    p (d • x) = hπ.deckProjection hp x₀ d • p x :=
  (existsUnique_deckProjection hπ hp x₀ d).choose_spec.1 x

section SimplyConnected
variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

private theorem exists_deck_lift (hπ : IsQuotientCoveringMap π Γ)
    (hp : IsCoveringMap p) (a : Γ) (x₀ x₁ : E) (hstart : p x₁ = a • p x₀) :
    ∃ d : coveringDeckGroup (π ∘ p), d • x₀ = x₁ ∧ ∀ x, p (d • x) = a • p x := by
  let : ContinuousConstSMul Γ X := hπ.toContinuousConstSMul
  let A : X ≃ₜ X := {
    toEquiv := MulAction.toPerm a
    continuous_toFun := continuous_const_smul a
    continuous_invFun := continuous_const_smul a⁻¹ }
  obtain ⟨F, hF₀, hF⟩ := hp.exists_homeomorph_lift A x₀ x₁ hstart
  let d : coveringDeckGroup (π ∘ p) := ⟨F.toEquiv, F.continuous, F.symm.continuous,
    fun x => by
      change π (p (F x)) = π (p x)
      rw [hF]
      exact hπ.map_smul a⟩
  exact ⟨d, hF₀, hF⟩

/-- Every regular deck transformation has an actual lift to the simply
connected upper cover, so the constructed deck projection is surjective. -/
theorem deckProjection_surjective (hπ : IsQuotientCoveringMap π Γ)
    (hp : IsCoveringMap p) (hsurj : Surjective p) (x₀ : E) :
    Surjective (hπ.deckProjection hp.continuous x₀) := by
  intro a
  obtain ⟨x₁, hx₁⟩ := hsurj (a • p x₀)
  obtain ⟨d, _, hd⟩ := exists_deck_lift hπ hp a x₀ x₁ hx₁
  refine ⟨d, ?_⟩
  exact (existsUnique_deckProjection hπ hp.continuous x₀ d).unique
    (hπ.deckProjection_apply hp.continuous x₀ d) hd

/-- A simply connected cover followed by a regular cover is a genuine
quotient covering by the full composite deck group. This derives the
composite covering property without an extra covering-composition premise. -/
theorem comp_isQuotientCoveringMap (hπ : IsQuotientCoveringMap π Γ)
    (hp : IsCoveringMap p) (hsurj : Surjective p) :
    IsQuotientCoveringMap (π ∘ p) (coveringDeckGroup (π ∘ p)) := by
  let : IsCancelSMul (coveringDeckGroup (π ∘ p)) E := by
    apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
    intro d x hfix
    have hpEq : (fun y => p (d • y)) = p := hπ.isCoveringMap.eq_of_comp_eq
      (hp.continuous.comp (continuous_const_smul d)) hp.continuous
      (by funext y; exact coveringDeckGroup_map d y) x (congrArg p hfix)
    have hdEq : (fun y => d • y) = id := hp.eq_of_comp_eq
      (continuous_const_smul d) continuous_id hpEq x hfix
    apply Subtype.ext
    exact Equiv.ext (congrFun hdEq)
  apply (hπ.isLocalHomeomorph.comp hp.isLocalHomeomorph).isQuotientCoveringMap_of_fibers
    (hπ.surjective.comp hsurj)
  intro x y
  constructor
  · intro hxy
    obtain ⟨a, ha⟩ := hπ.apply_eq_iff_mem_orbit.mp hxy
    obtain ⟨d, hd, _⟩ := exists_deck_lift hπ hp a y x ha.symm
    exact ⟨d, hd⟩
  · rintro ⟨d, rfl⟩
    exact coveringDeckGroup_map d y

end SimplyConnected
end IsQuotientCoveringMap

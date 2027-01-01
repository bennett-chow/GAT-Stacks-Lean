/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.Polar
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Perm.Subgroup

/-! # Bounded-order subgroups of the orthogonal group up to genuine orthogonal conjugacy -/

noncomputable section
open Set Finset
namespace DifferentialGeometry.FourManifold
variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "O" => V ≃ₗᵢ[ℝ] V

/-- Bounded order gives a finite catalogue of conjugacy classes in O(n), uniformly across
all abstract group laws. Cayley's permutation representation and finite-dimensional
compactness produce the list; the polar intertwiner gives orthogonal conjugacy. -/
theorem exists_finite_orthogonal_subgroup_models (N : ℕ) :
    ∃ models : Finset (Subgroup O),
      (∀ Δ ∈ models, Finite Δ ∧ Nat.card Δ ≤ N) ∧
      ∀ (Γ : Subgroup O) [Finite Γ], Nat.card Γ ≤ N → ∃ Δ ∈ models,
        ∃ U : O, Γ.map (MulAut.conj U).toMonoidHom = Δ := by
  classical
  let I := Σ m : Fin (N+1), Subgroup (Equiv.Perm (Fin m.val))
  let : ∀ m : Fin (N+1), Finite (Subgroup (Equiv.Perm (Fin m.val))) :=
    fun m => Finite.of_injective (SetLike.coe : Subgroup (Equiv.Perm (Fin m.val)) → Set _)
      SetLike.coe_injective
  let : Fintype I := Fintype.ofFinite I
  let reps (i : I) := (exists_finite_orthogonal_action_models
    (univ : Set (i.2 →* O))).choose
  have hrep (i : I) (ρ : i.2 →* O) : ∃ σ ∈ reps i, ∃ U : O,
      ∀ d v, U (ρ d v) = σ d (U v) := by
    obtain ⟨σ,hσ,A,hA⟩ := (exists_finite_orthogonal_action_models
      (univ : Set (i.2 →* O))).choose_spec.2 ρ trivial
    exact ⟨σ,hσ,exists_orthogonal_intertwiner_of_linear ρ σ A hA⟩
  let allModels : Finset (Subgroup O) := Finset.univ.biUnion
    (fun i => (reps i).image (fun σ => σ.range))
  refine ⟨allModels.filter (fun Δ => Finite Δ ∧ Nat.card Δ ≤ N),?_,?_⟩
  · exact fun Δ hΔ => (Finset.mem_filter.mp hΔ).2
  · intro Γ hfinite hcard
    let : Fintype Γ := Fintype.ofFinite Γ
    let m : Fin (N+1) := ⟨Fintype.card Γ,by
      apply Nat.lt_succ_iff.mpr
      rwa [Fintype.card_eq_nat_card]⟩
    let e : Γ ≃ Fin m.val := Fintype.equivFin Γ
    let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Γ Γ)
    have hf : Function.Injective f := e.permCongrHom.injective.comp MulAction.toPerm_injective
    let i : I := ⟨m,f.range⟩
    let b : Γ ≃* i.2 := MonoidHom.ofInjective hf
    let ρ : i.2 →* O := Γ.subtype.comp b.symm.toMonoidHom
    obtain ⟨σ,hσ,U,hU⟩ := hrep i ρ
    have hconj (d : i.2) : MulAut.conj U (ρ d) = σ d := by
      apply LinearIsometryEquiv.ext
      intro w
      obtain ⟨v,rfl⟩ := U.surjective w
      change U (ρ d (U.symm (U v))) = σ d (U v)
      rw [U.symm_apply_apply,hU]
    have heq : Γ.map (MulAut.conj U).toMonoidHom = σ.range := by
      ext T
      constructor
      · rintro ⟨S,hS,rfl⟩
        let d := b ⟨S,hS⟩
        refine ⟨d,(hconj d).symm.trans ?_⟩
        have hh : ρ d = S := congrArg Subtype.val (b.symm_apply_apply ⟨S,hS⟩)
        rw [hh]; rfl
      · rintro ⟨d,rfl⟩
        exact ⟨ρ d,(b.symm d).property,hconj d⟩
    refine ⟨σ.range,Finset.mem_filter.mpr ⟨?_,?_⟩,U,heq⟩
    · exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
        Finset.mem_image_of_mem _ hσ⟩
    · rw [← heq,Subgroup.card_map_of_injective (MulAut.conj U).injective]
      exact ⟨Finite.of_surjective _ (Γ.equivMapOfInjective _ (MulAut.conj U).injective).surjective,
        hcard⟩

end DifferentialGeometry.FourManifold

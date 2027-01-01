import RicciFlow.CheegerNaber2015.FourManifold.BoundedQuotient.OrbitConjugacy
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.BoundedGroups

/-! All bounded-order round quotient models have a representative in one finite list
up to a based isometry of the entire orbit space. -/
noncomputable section
open Set Metric Manifold
open scoped Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "O" => V ≃ₗᵢ[ℝ] V
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

theorem exists_finite_marked_quotient_models_of_bounded_order (N : ℕ) :
    ∃ models : Finset (RoundSphereQuotient.{0,0} V 3),
      (∀ D ∈ models, Nat.card D.Γ ≤ N) ∧
      ∀ Q : RoundSphereQuotient.{0,0} V 3, Nat.card Q.Γ ≤ N →
        ∃ D ∈ models, HasMarkedQuotientIsometry Q D := by
  classical
  obtain ⟨T,hT,hcov⟩ := exists_finite_orthogonal_subgroup_models (ι := Fin 4) N
  let Realized (G : Subgroup O) := ∃ Q : RoundSphereQuotient.{0,0} V 3,
    Nat.card Q.Γ ≤ N ∧ ∃ A : O, Q.ρ.range.map (MulAut.conj A).toMonoidHom = G
  let I := T.filter Realized
  have hi (i : I) : Realized i.val := (Finset.mem_filter.mp i.property).2
  let D (i : I) := (hi i).choose
  have hD (i : I) : Nat.card (D i).Γ ≤ N ∧
      ∃ A : O, (D i).ρ.range.map (MulAut.conj A).toMonoidHom = i.val := (hi i).choose_spec
  refine ⟨Finset.univ.image D,?_,?_⟩
  · intro Q hQ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hQ
    exact (hD i).1
  intro Q hQ
  let := deckFintype Q
  have ho : Nat.card Q.ρ.range ≤ N :=
    (Nat.card_le_card_of_surjective _ Q.ρ.rangeRestrict_surjective).trans hQ
  obtain ⟨G,hG,A,hA⟩ := hcov Q.ρ.range ho
  let i : I := ⟨G,Finset.mem_filter.mpr ⟨hG,Q,hQ,A,hA⟩⟩
  let := deckFintype (D i)
  let : Finite G := (hT G hG).1
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨B,hB⟩ := (hD i).2
  obtain ⟨F,hF⟩ := exists_orbit_isometry_of_orthogonal_conjugation Q.ρ.range G A hA
  obtain ⟨L,hL⟩ := exists_orbit_isometry_of_orthogonal_conjugation (D i).ρ.range G B hB
  refine ⟨D i,Finset.mem_image_of_mem _ (Finset.mem_univ _),F.trans L.symm,?_⟩
  change L.symm (F _) = _
  apply L.injective
  simp only [L.apply_symm_apply,hF,hL,map_zero]

end DifferentialGeometry.FourManifold

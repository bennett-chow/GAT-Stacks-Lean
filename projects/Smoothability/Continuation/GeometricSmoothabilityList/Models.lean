import Continuation.AdmissibleIntersectionForms.Classification
import Continuation.GeometricModelSums.Projective
import Continuation.GeometricEvenModels.Presentation

/-! The actual connected-sum models for the admissible integral intersection forms. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm
open TauCeti.IntegralLattice
open scoped Manifold ContDiff
namespace Smoothability
open Realization Realization.OrientedFourModel

/-- The displayed models use the actual chart-sum quotients with prescribed orientations.
The even family has n Kummer summands and r sphere-product summands. -/
def IsListedSmoothFourModel (X : OrientedFourModel) : Prop :=
  (∃ p q : ℕ, 0 < p + q ∧ X = signedProjectiveSum p q) ∨
    ∃ ε : ℤ, IsUnit ε ∧ ∃ n r : ℕ, X = evenModel ε n r

/-- The homeomorphism list is a statement about the given topology of the original
space. The empty even sum denotes the standard four-sphere. -/
def IsHomeomorphicToListedSmoothFourModel (M : Type) [TopologicalSpace M] : Prop :=
  ∃ X : OrientedFourModel, IsListedSmoothFourModel X ∧ Nonempty (M ≃ₜ X.carrier)

theorem smoothable_of_homeomorphicToListedSmoothFourModel {M : Type} [TopologicalSpace M]
    (h : IsHomeomorphicToListedSmoothFourModel M) : Smoothable (𝓡 4) M := by
  obtain ⟨X, _, ⟨e⟩⟩ := h
  exact (smoothable_homeomorph_iff e).mpr (smoothable_of_isManifold (I := 𝓡 4))

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

omit [T2Space M] [CompactSpace M] [ChartedSpace Model4 M] [SimplyConnectedSpace M] in
/-- The original integral form lies in the list exactly when it is integrally isometric
to the original oriented singular cup form on one of the named geometric models. -/
theorem hasAdmissibleIntersectionForm_iff_listed_model_isometry (u : integralSingularHomology 4 M) :
    HasAdmissibleIntersectionForm u ↔ ∃ X : OrientedFourModel, IsListedSmoothFourModel X ∧
      Nonempty ((intersectionForm u).IsometryEquiv (intersectionForm X.fundamental)) := by
  constructor
  · rintro (⟨p, q, hp, ⟨e⟩⟩ | ⟨ε, hε, n, r, ⟨e⟩⟩)
    · obtain ⟨f⟩ := signedProjectiveSum_intersection_form p q
      exact ⟨_, Or.inl ⟨p, q, hp, rfl⟩, ⟨e.trans f.symm⟩⟩
    · obtain ⟨f⟩ := evenModel_intersectionForm_isometry ε hε n r
      exact ⟨_, Or.inr ⟨ε, hε, n, r, rfl⟩, ⟨e.trans f.symm⟩⟩
  · rintro ⟨X, hX, ⟨e⟩⟩
    rcases hX with ⟨p, q, hp, rfl⟩ | ⟨ε, hε, n, r, rfl⟩
    · obtain ⟨f⟩ := signedProjectiveSum_intersection_form p q
      exact Or.inl ⟨p, q, hp, ⟨e.trans f⟩⟩
    · obtain ⟨f⟩ := evenModel_intersectionForm_isometry ε hε n r
      exact Or.inr ⟨ε, hε, n, r, ⟨e.trans f⟩⟩

/-- For any smoothing of the given topology, the Donaldson and hypothesized tangent-Spin
11/8 conclusions select a named model and an isometry of its original integral form. -/
theorem exists_listed_model_isometry_of_smoothable
    (hX2 : DonaldsonDiagonalization) (hX3 : actualSpinElevenEighthsStatement)
    (hs : Smoothable (𝓡 4) M) (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    ∃ X : OrientedFourModel, IsListedSmoothFourModel X ∧
      Nonempty ((intersectionForm u).IsometryEquiv (intersectionForm X.fundamental)) :=
  (hasAdmissibleIntersectionForm_iff_listed_model_isometry u).mp
    (hasAdmissibleIntersectionForm_of_smoothable hX2 hX3 hs u hu)

end Smoothability

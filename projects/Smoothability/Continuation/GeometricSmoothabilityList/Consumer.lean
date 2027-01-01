import Continuation.GeometricSmoothabilityList.All

/-! A homeomorphism with the explicitly empty model supplies a smoothing on the given topology. -/
noncomputable section
open IndexTheory.Donaldson Smoothability Smoothability.Realization
open Smoothability.Realization.OrientedFourModel
open scoped Manifold ContDiff
example {M : Type} [TopologicalSpace M] (e : M ≃ₜ Sphere4) : Smoothable (𝓡 4) M := by
  apply smoothable_of_homeomorphicToListedSmoothFourModel
  exact ⟨evenModel 1 0 0, Or.inr ⟨1, isUnit_one, 0, 0, rfl⟩, ⟨e⟩⟩

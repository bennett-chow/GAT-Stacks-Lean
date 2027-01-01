import Continuation.KirbySiebenmannVectorPullback.All

/-! Pull the actual tangent vector bundle along an arbitrary continuous map of compact bases. -/
noncomputable section
open CategoryTheory Bundle IndexTheory.Donaldson Manifold Smoothability
open scoped Manifold ContDiff
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M] {A : TopCat.{0}} [CompactSpace A] [T2Space A]

example (g : C(A, M)) (d : ℕ) :
    vectorBundleClassifierPullback (B := A) Model4 ((g : A → M) *ᵖ (TangentSpace I₄)) d =
      tangentClassifierPullback M d ≫ TopCat.singularCohomologyMap (TopCat.ofHom g) d := by
  rw [tangentClassifierPullback_eq_vectorBundle]
  exact vectorBundleClassifierPullback_natural (A := A) (B := TopCat.of M) Model4 _ g d

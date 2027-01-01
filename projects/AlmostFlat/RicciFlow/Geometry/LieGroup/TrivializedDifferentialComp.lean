/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.ProductDifferential

/-! # Chain rule for the actual logarithmic differential -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
  {K' : Type*} [TopologicalSpace K'] {J' : ModelWithCorners ℝ P' K'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace K' M']

/-- Precomposition pulls back the actual logarithmic differential through the
actual derivative of the domain map. -/
theorem leftTrivializedDifferential_comp {f : M' → G} {h : M → M'} {x : M}
    (hf : MDifferentiableAt J' I f (h x)) (hh : MDifferentiableAt J J' h x) :
    leftTrivializedDifferential (I := I) (J := J) (f ∘ h) x =
      (leftTrivializedDifferential (I := I) (J := J') f (h x)).comp (mfderiv J J' h x) := by
  unfold leftTrivializedDifferential
  rw [mfderiv_comp x hf hh]
  rfl

end LieGroup

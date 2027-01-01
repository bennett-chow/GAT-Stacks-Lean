/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakDevelopmentManifold
import RicciFlow.Geometry.LieGroup.DevelopmentCoframeManifold

/-! # Global weak coframe development is an actual C¹ local diffeomorphism -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold MeasureTheory Set
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [I.Boundaryless]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
private local instance : CompleteSpace P := FiniteDimensional.complete ℝ P

/-- A chartwise continuous weak coframe produces one unique normalized global
C¹ development, and that actual map has a C¹ local inverse at every point.
Global surjectivity and a global inverse require the separate completeness step. -/
theorem existsUnique_C1_global_development_of_weak_coframe_in_charts
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (hc : c 0 = 1)
    (omega : ∀ x : N, TangentSpace J x →L[ℝ] GroupLieAlgebra I G)
    (homega : ∀ p, ContinuousOn (oneFormInExtChart omega p) (extChartAt J p).target)
    (hweak : ∀ p, HasWeakMaurerCartanEquationOn (I := I) (G := G)
      (oneFormInExtChart omega p) (extChartAt J p).target μ)
    (hcoframe : ∀ x, Function.Bijective (omega x)) (p : N) (g₀ : G) :
    ∃! F : N → G, ContMDiff J I 1 F ∧ F p = g₀ ∧
      (∀ x, leftTrivializedDifferential (I := I) (J := J) F x = omega x) ∧
      IsLocalDiffeomorph J I 1 F := by
  obtain ⟨F, ⟨hF, hFp, hdf⟩, hunique⟩ :=
    existsUnique_C1_global_development_of_weak_in_charts c hc omega homega hweak p g₀
  refine ⟨F, ⟨hF, hFp, hdf, ?_⟩, ?_⟩
  · intro x
    let e : P ≃L[ℝ] E :=
      (LinearEquiv.ofBijective (omega x).toLinearMap (hcoframe x)).toContinuousLinearEquiv
    apply isLocalDiffeomorphAt_C1_of_leftTrivializedDifferential_equiv_on_manifold
      F hF.contMDiffOn isOpen_univ (mem_univ x) e
    intro v
    exact congrArg (fun A : TangentSpace J x →L[ℝ] GroupLieAlgebra I G => A v) (hdf x)
  · rintro F' ⟨hF', hFp', hdf', _⟩
    exact hunique F' ⟨hF', hFp', hdf'⟩

end LieGroup

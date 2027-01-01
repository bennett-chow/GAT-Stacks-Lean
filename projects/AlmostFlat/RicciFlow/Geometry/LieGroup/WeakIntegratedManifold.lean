/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakCoefficientTransport
import RicciFlow.Geometry.LieGroup.WeakDevelopmentManifoldCoframe
import RicciFlow.Geometry.LieGroup.SolvableIntegration

/-! # Global weak coframe development in the specified integrating group

The original inner product core and Lie bracket determine the weak equation.
The actual specified tangent Lie equivalence transports it, and the constructed
global map has exactly j⁻¹ ∘ θ ∘ dF = omega in the original algebra.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold MeasureTheory Set LieGroup
open scoped Manifold ContDiff
namespace LieAlgebra.OrderedIntegration
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
private local instance (s : OrderedIntegration L) :
    LieGroup s.model (minSmoothness ℝ 3) s.Group :=
  LieGroup.of_le (n := ∞) (by simp)

/-- A chartwise continuous weak coframe in the original algebra produces a
unique normalized global C¹ development into the same actual integrating group,
with the exact specified-coefficient pullback identity and actual C¹ local inverses. -/
theorem existsUnique_C1_global_development_of_weak_coframe_in_charts (s : OrderedIntegration L)
    (omega : ∀ x : N, TangentSpace J x →L[ℝ] L)
    (homega : ∀ p, ContinuousOn (oneFormInExtChart omega p) (extChartAt J p).target)
    (hweak : ∀ p, HasWeakMaurerCartanEquationOn
      (oneFormInExtChart omega p) (extChartAt J p).target μ)
    (hcoframe : ∀ x, Function.Bijective (omega x)) (p : N) (g₀ : s.Group) :
    ∃! F : N → s.Group, ContMDiff J s.model 1 F ∧ F p = g₀ ∧
      (∀ x, s.tangentEquiv.toLinearEquiv.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
        (leftTrivializedDifferential (I := s.model) (J := J) F x) = omega x) ∧
      IsLocalDiffeomorph J s.model 1 F := by
  let e : L ≃L[ℝ] GroupLieAlgebra s.model s.Group :=
    s.tangentEquiv.toLinearEquiv.toContinuousLinearEquiv
  let eta : ∀ x : N, TangentSpace J x →L[ℝ] GroupLieAlgebra s.model s.Group :=
    fun x => e.toContinuousLinearMap.comp (omega x)
  have heta (x : N) : ContinuousOn (oneFormInExtChart eta x) (extChartAt J x).target := by
    change ContinuousOn (fun z => e.toContinuousLinearMap.comp (oneFormInExtChart omega x z)) _
    exact continuousOn_const.clm_comp (homega x)
  have hweaketa (x : N) : LieGroup.HasWeakMaurerCartanEquationOn
      (I := s.model) (G := s.Group) (oneFormInExtChart eta x) (extChartAt J x).target μ := by
    change LieGroup.HasWeakMaurerCartanEquationOn (I := s.model) (G := s.Group)
      (fun z => e.toContinuousLinearMap.comp (oneFormInExtChart omega x z)) _ μ
    exact (hweak x).comp_tangentEquiv s.tangentEquiv
  have heco (x : N) : Function.Bijective (eta x) := e.bijective.comp (hcoframe x)
  obtain ⟨F, ⟨hF, hFp, hdf, hloc⟩, hunique⟩ :=
    LieGroup.existsUnique_C1_global_development_of_weak_coframe_in_charts
      s.coordinates.diffeomorph s.coordinates.zero eta heta hweaketa heco p g₀
  refine ⟨F, ⟨hF, hFp, ?_, hloc⟩, ?_⟩
  · intro x
    change e.symm.toContinuousLinearMap.comp
      (leftTrivializedDifferential (I := s.model) (J := J) F x) = omega x
    rw [hdf x]
    ext v
    exact e.symm_apply_apply (omega x v)
  · rintro F' ⟨hF', hFp', hdf', hloc'⟩
    apply hunique F' ⟨hF', hFp', ?_, hloc'⟩
    intro x
    ext v
    apply e.symm.injective
    change e.symm (leftTrivializedDifferential (I := s.model) (J := J) F' x v) =
      e.symm (e (omega x v))
    rw [e.symm_apply_apply]
    exact congrArg (fun A : TangentSpace J x →L[ℝ] L => A v) (hdf' x)

end LieAlgebra.OrderedIntegration

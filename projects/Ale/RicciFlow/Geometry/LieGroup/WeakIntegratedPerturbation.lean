/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakIntegratedComplete
import RicciFlow.Analysis.Normed.Operator.RelativePerturbation

/-! # Complete development of a small weak coframe perturbation

A relative error strictly smaller than one supplies both invertibility of
the actual corrected coframe and the metric lower bound required for complete
development. Neither of those conclusions is passed in as an assumption.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold MeasureTheory Set LieGroup DifferentialGeometry
open scoped Manifold ContDiff
namespace LieAlgebra.OrderedIntegration
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NeZero (Module.finrank ℝ P)]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [T2Space N] [T2Space (TangentBundle J N)] [SigmaCompactSpace N]
  [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
private local instance (s : OrderedIntegration L) :
    LieGroup s.model (minSmoothness ℝ 3) s.Group :=
  LieGroup.of_le (n := ∞) (by simp)

/-- A continuous weak MC form uniformly close to an actual metric coframe
develops uniquely to a normalized global C1 diffeomorphism. -/
theorem existsUnique_C1_diffeomorph_of_weak_coframe_perturbation (s : OrderedIntegration L)
    (g : SmoothRiemannianMetric J N) (hg : RiemannianMetricComplete g)
    (q : ∀ x : N, TangentSpace J x ≃L[ℝ] L)
    (hq : ∀ x : N, ∀ v : TangentSpace J x, ‖q x v‖ = Real.sqrt (g.inner x v v))
    (omega : ∀ x : N, TangentSpace J x →L[ℝ] L)
    (homega : ∀ p, ContinuousOn (oneFormInExtChart omega p) (extChartAt J p).target)
    (hweak : ∀ p, HasWeakMaurerCartanEquationOn
      (oneFormInExtChart omega p) (extChartAt J p).target μ)
    {r : ℝ} (hr : r < 1)
    (hclose : ∀ x : N, ∀ v : TangentSpace J x,
      ‖omega x v - q x v‖ ≤ r * ‖q x v‖) (p : N) :
    ∃! d : N ≃ₘ^1⟮J, s.model⟯ s.Group, d p = 1 ∧
      ∀ x, s.tangentEquiv.toLinearEquiv.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
        (leftTrivializedDifferential (I := s.model) (J := J) d x) = omega x := by
  apply s.existsUnique_C1_diffeomorph_of_complete_weak_coframe g hg omega homega hweak
    (fun x => (omega x).bijective_of_relative_sub_le (q x) hr (hclose x))
    (inv_nonneg.mpr (sub_pos.mpr hr).le) _ p
  intro x v
  rw [← hq x v]
  exact (omega x).norm_reference_le_of_relative_sub_le (q x).toContinuousLinearMap
    hr (hclose x) v

end LieAlgebra.OrderedIntegration

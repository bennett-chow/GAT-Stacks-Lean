/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakIntegratedManifold
import RicciFlow.Geometry.LieGroup.IntegrationMetric
import RicciFlow.Geometry.Metric.GlobalInverse

/-! # Complete weak coframes give global C1 diffeomorphisms

The actual developing map of a continuous weak Maurer--Cartan coframe is
globally invertible when the original coframe has a uniform lower bound
relative to a complete smooth source metric. The target is the specified
integrating group, with its specified tangent Lie equivalence and original
coefficient inner product. No completeness of a rough coframe metric is assumed.
The conclusion retains C1 regularity; it does not assert a smoothing theorem.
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

/-- A uniformly nondegenerate continuous weak coframe on a simply connected
complete smooth Riemannian manifold has a unique normalized global C1
development diffeomorphism into the specified integrating group. -/
theorem existsUnique_C1_diffeomorph_of_complete_weak_coframe (s : OrderedIntegration L)
    (g : SmoothRiemannianMetric J N) (hg : RiemannianMetricComplete g)
    (omega : ∀ x : N, TangentSpace J x →L[ℝ] L)
    (homega : ∀ p, ContinuousOn (oneFormInExtChart omega p) (extChartAt J p).target)
    (hweak : ∀ p, HasWeakMaurerCartanEquationOn
      (oneFormInExtChart omega p) (extChartAt J p).target μ)
    (hcoframe : ∀ x, Function.Bijective (omega x))
    {C : ℝ} (hC : 0 ≤ C)
    (hlower : ∀ x : N, ∀ v : TangentSpace J x,
      Real.sqrt (g.inner x v v) ≤ C * ‖omega x v‖) (p : N) :
    ∃! d : N ≃ₘ^1⟮J, s.model⟯ s.Group, d p = 1 ∧
      ∀ x, s.tangentEquiv.toLinearEquiv.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
        (leftTrivializedDifferential (I := s.model) (J := J) d x) = omega x := by
  let : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨F, ⟨hF, hFp, hdf, hloc⟩, hunique⟩ :=
    s.existsUnique_C1_global_development_of_weak_coframe_in_charts
      omega homega hweak hcoframe p 1
  let c : (s.Index → ℝ) ≃ₘ^1⟮𝓘(ℝ, s.Index → ℝ), s.model⟯ s.Group :=
    { s.coordinates.diffeomorph.toEquiv with
      contMDiff_toFun := s.coordinates.diffeomorph.contMDiff.of_le (by simp)
      contMDiff_invFun := s.coordinates.diffeomorph.symm.contMDiff.of_le (by simp) }
  have hc : c 0 = F p := s.coordinates.zero.trans hFp.symm
  obtain ⟨d, hd⟩ := Geometry.exists_C1_diffeomorph_of_complete_tangent_bound
    g hg (s.integrationMetric cL) hloc hC (by
      intro x v
      rw [s.integrationMetric_sqrt_inner_mfderiv F omega hdf]
      exact hlower x v) c p hc
  refine ⟨d, ?_, ?_⟩
  · change (d : N → s.Group) p = 1 ∧ _
    rw [hd]
    exact ⟨hFp, hdf⟩
  · rintro d' ⟨hd'p, hdf'⟩
    apply DFunLike.ext
    intro x
    have he := hunique (d' : N → s.Group)
      ⟨d'.contMDiff, hd'p, hdf', d'.isLocalDiffeomorph⟩
    exact congrFun (he.trans hd.symm) x

end LieAlgebra.OrderedIntegration

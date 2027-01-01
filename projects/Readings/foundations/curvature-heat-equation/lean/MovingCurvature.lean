/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.PulledCurvatureEvolution

/-! # Ricci flow curvature in an isometric moving frame

These statements follow the metric gauge and pulled curvature evolution of
Ziyang Qin and the DifferentialGeometry contributors at 10ddf1ae.
-/

noncomputable section

namespace RicciFlow.Geometry.MovingCurvature

open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]


-- BEGIN READER regular_metric_isometry
theorem regular_metric_isometry
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hJD : J ⊆ D.regular)
    (h : RiemannianMetric V) (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => (⟨x, (ι₀ x).toContinuousLinearMap⟩ : TotalSpace (F →L[ℝ] E)
        (fun x => V x →L[ℝ] TangentSpace I x))))
    (h₀ : ∀ x v w, (S.family.metric t₀).inner x (ι₀ x v) (ι₀ x w) = h.inner x v w) :
    ∃ ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x,
      (∀ x, ι t₀ x = ι₀ x) ∧
      (∀ x v, ∀ t ∈ J, HasDerivWithinAt (fun s => ι s x v)
        (ricciSharp (I := I) (S.family.metric t) x (ι t x v)) J t) ∧
      ∀ t ∈ J, ∀ x v w, (S.family.metric t).inner x (ι t x v) (ι t x w) = h.inner x v w := by
  obtain ⟨ι, hi, _, _, hv, hg⟩ :=
    exists_uhlenbeck_isometry_on_interval S hS hJ ht₀ hJD h ι₀ hι₀ h₀
  exact ⟨ι, hi, hv, hg⟩
-- END READER regular_metric_isometry

-- BEGIN READER four_moving_slots
theorem four_moving_slots
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime) (x : M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : ℝ → F ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ∀ v, HasDerivWithinAt (fun s => ι s v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t v)) J t)
    (v : Fin 4 → F) :
    HasDerivWithinAt (fun s => S.base.rm04 s x (fun q => ι s (v q)))
      (roughLap0SField (S.family.metric t) (S.base.rm04 t) x (fun q => ι t (v q)) -
        2 * curvatureQuadraticCombination (S.family.metric t) (S.base.rm04 t) x
          (fun q => ι t (v q))) J t := by
  exact riemann_pullback_hasDerivWithinAt_of_ricci_ode S hS t x ι hι v
-- END READER four_moving_slots

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]


-- BEGIN READER pulled_curvature_heat_equation
theorem pulled_curvature_heat_equation
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) 1
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap))
    (x : M) (hode : ∀ v, HasDerivWithinAt (fun s => ι s x v)
      (ricciSharp (I := I) (S.family.metric t) x (ι t x v)) J t) :
    HasDerivWithinAt
      (fun s => (S.base.rm04 s x).compContinuousLinearMap
        (fun _ => (ι s x).toContinuousLinearMap))
      (rawBundleConnLap (S.family.metric t)
        (CovariantDerivative.multilinear
          (CovariantDerivative.pullbackFiberwiseLinearEquiv
            (fun y => (ι t y).toLinearEquiv) hι.clm_bundle_map
            (LeviCivita (S.family.metric t))) 4)
        (fun y => (S.base.rm04 t y).compContinuousLinearMap
          (fun _ => (ι t y).toContinuousLinearMap)) x -
        (2 : ℝ) • (curvatureQuadraticCombination (S.family.metric t)
          (S.base.rm04 t) x).compContinuousLinearMap
            (fun _ => (ι t x).toContinuousLinearMap)) J t := by
  exact riemann_pullback_tensor_hasDerivWithinAt_laplacian_of_ricci_ode S hS t ι hι x hode
-- END READER pulled_curvature_heat_equation

end RicciFlow.Geometry.MovingCurvature

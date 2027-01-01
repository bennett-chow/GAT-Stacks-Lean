/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineNativeSolution
import RicciFlow.VolumeDichotomy.SpatialDiffeomorphFactorNoncollapse
import DifferentialGeometry.Geometry.Flow.RicciFlow.LocalProduct
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Locality
import DifferentialGeometry.Geometry.Metric.CompletenessPullback
import DifferentialGeometry.Geometry.Metric.Product.Completeness

/-! # A fixed genuine product yields an actual complete ancient Ricci factor

The ambient native flow runs past zero. The actual product is restricted to the
closed ancient domain only after local Ricci-flow naturality has been applied.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N]

/-- The actual factor solution on the closed ancient domain, with its metric
and every geometric field derived canonically from h. -/
def fixedProductAncientSolution (h : ℝ → SmoothRiemannianMetric J N) :
    SolutionOn (I := J) (M := N) (RealTimeInterval.infiniteClosed 0 0 le_rfl) :=
  {base := {metric := h}}

omit [SigmaCompactSpace N] in
/-- A fixed genuine line-product of an actual native Ricci flow is an actual
ordinary ancient factor, including the terminal time zero. -/
theorem fixedProductAncientSolution_isSolutionOn
    {g : ℝ → SmoothRiemannianMetric I M} {τ : ℝ} (hτ : 0 < τ)
    (hg : RicciFlow.Geometry.IsRicciFlowOn g (Iio τ))
    (h : ℝ → SmoothRiemannianMetric J N) (Φ : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ, ℝ), I⟯ M)
    (hprod : ∀ r ∈ Iio τ, Diffeomorph.pullbackMetricCross (g r) Φ =
      (h r).prod (euclideanMetric (E := ℝ))) :
    IsSolutionOn (fixedProductAncientSolution h) := by
  apply isSolutionOn_of_local_time_restrictions
  intro t ht
  change t ≤ 0 at ht
  let a := t-2
  let b := t+τ/2
  have hab : a < b := by dsimp [a,b]; linarith
  have hsub : Icc a b ⊆ Iio τ := by
    intro r hr
    change r < τ
    dsimp [b] at hr
    linarith [hr.2]
  let S := nativeWorldlineClosedSolution g a b hab.le
  have hS := nativeWorldlineClosedSolution_isSolutionOn hg hab hsub
  let α := t-1
  let β := t+τ/4
  have ha : t ∈ Ioo α β := by dsimp [α,β]; constructor <;> linarith
  have hreg : Ioo α β ⊆ (RealTimeInterval.closed a b hab.le).regular := by
    intro r hr
    change a < r ∧ r < b
    dsimp [a,b,α,β] at *
    constructor <;> linarith [hr.1,hr.2]
  have hlocal (r : ℝ) (hr : r ∈ Ioo α β) :
      localPullMetric (S.family.metric r) Φ Φ.isLocalDiffeomorph =
        (h r).prod (euclideanMetric (E := ℝ)) := by
    have hrτ : r ∈ Iio τ := by
      change r < τ
      dsimp [α,β] at hr
      linarith [hr.2]
    have he : localPullMetric (g r) Φ Φ.isLocalDiffeomorph =
        Diffeomorph.pullbackMetricCross (g r) Φ := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      exact (localPullMetric_inner (g r) Φ Φ.isLocalDiffeomorph x v w).trans
        (Diffeomorph.pullbackMetricCross_inner (g r) Φ x v w).symm
    exact he.trans (hprod r hrτ)
  have hfactor := isSolutionOn_fst_of_local_product S hS h
    (fun _ => euclideanMetric (E := ℝ)) Φ Φ.isLocalDiffeomorph (0:ℝ) ha hreg hlocal
  refine ⟨Ioo α β,isOpen_Ioo,ha,RealTimeInterval.openInterval α β t ha,?_,?_,?_⟩
  · exact fun r hr => hr.2
  · exact fun r hr => hr.2
  · exact hfactor

/-- Actual complete ambient slices and ambient spatial noncollapse transfer to
this same actual ancient factor. No factor Ricci-flow existence is assumed. -/
theorem fixed_product_complete_ancient_noncollapsed_factor
    [SigmaCompactSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {τ κ : ℝ} (hτ : 0 < τ)
    (hg : RicciFlow.Geometry.IsRicciFlowOn g (Iio τ))
    (h : ℝ → SmoothRiemannianMetric J N) (Φ : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ, ℝ), I⟯ M)
    (hprod : ∀ r ∈ Iio τ, Diffeomorph.pullbackMetricCross (g r) Φ =
      (h r).prod (euclideanMetric (E := ℝ)))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (hcomplete : ∀ r ≤ 0, RiemannianMetricComplete (g r))
    (hnc : ∀ r ≤ 0, SpatialScalarNoncollapse (g r) κ) :
    IsSolutionOn (fixedProductAncientSolution h) ∧
      (∀ r ≤ 0, RiemannianMetricComplete (h r)) ∧
      ∀ r ≤ 0, SpatialScalarNoncollapse (h r) (κ/2) := by
  refine ⟨fixedProductAncientSolution_isSolutionOn hτ hg h Φ hprod,?_,?_⟩
  · intro r hr
    have hp := riemannianMetricComplete_pullbackMetricCross (hcomplete r hr) Φ
    rw [hprod r (lt_of_le_of_lt hr hτ)] at hp
    exact RiemannianMetricComplete.fst_of_prod hp (0:ℝ)
  · intro r hr
    exact spatialScalarNoncollapse_of_diffeomorph_product_real (g r) (h r) Φ
      (hprod r (lt_of_le_of_lt hr hτ)) hdim (hnc r hr)
end RicciFlow.VolumeDichotomy

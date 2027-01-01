/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationarySpacetimeEmbedding
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SmoothTestEvolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryEntropyFlat
import RicciFlow.Geometry.RicciFlow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Solution
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-! # Canonical Ricci-flow coordinates on the physical smooth steady model -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g (-f) 0)
local notation "Φ" => canonicalFlowDiffeomorph g (-f) 0 hc hs
local notation "G" => canonicalMetricFamily g (-f) 0 hc hs

private theorem zero_domain (t : ℝ) : t ∈ canonicalTimeDomain 0 := by
  rw [canonicalTimeDomain_zero_eq_univ]
  exact mem_univ _

/-- The physical steady gauge is a smooth Ricci flow on the entire real time axis. -/
theorem isRicciFlowOn_steady_canonical_univ : RicciFlow.Geometry.IsRicciFlowOn G univ := by
  apply RicciFlow.Geometry.isRicciFlowOn_of_isOpen isOpen_univ ordConnected_univ
  · intro c _ d _ hcd
    exact (canonicalSolutionOn_isSolutionOn g (-f) 0 hc hs (.closed c d hcd)
      (fun t _ => zero_domain t)).smoothMetric
  · intro t _ x v w
    exact canonicalMetricFamily_ricciFlow g (-f) 0 hc hs (zero_domain t) x v w

theorem isRicciFlowOn_steady_canonical : RicciFlow.Geometry.IsRicciFlowOn G (Iio (0 : ℝ)) :=
  (isRicciFlowOn_steady_canonical_univ g f hc hs).mono (subset_univ _)

/-- A canonical steady time slice is exactly the pullback of the original metric. -/
theorem steady_canonical_metric_pullback (t : ℝ) :
    G t = Diffeomorph.pullbackMetricCross g (Φ t) := by
  rw [canonicalMetricFamily_eq g (-f) 0 hc hs (zero_domain t), canonicalMetric,
    canonicalFlowParameter_of_zero, Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
  congr 1
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  change (1 - 0 * t) * g.inner x v w = g.inner x v w
  ring

/-- The time-dependent soliton diffeomorphisms act by a homeomorphism of the entire
physical product, with a time-dependent inverse. -/
def steadyProductGauge : (M × Iio (0 : ℝ)) ≃ₜ (M × Iio (0 : ℝ)) := by
  have hΦ : Continuous (fun z : ℝ × M => canonicalFlowMap g (-f) 0 hc hs z.1 z.2) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    simpa only [canonicalFlowParameter_of_zero] using
      (canonicalFlowMap_contMDiffAt g (-f) 0 hc hs (zero_domain z.1) z.2).continuousAt
  refine { toFun := fun q => (Φ q.2 q.1, q.2)
           invFun := fun q => ((Φ q.2).symm q.1, q.2)
           left_inv := fun q => Prod.ext ((Φ q.2).symm_apply_apply _) rfl
           right_inv := fun q => Prod.ext ((Φ q.2).apply_symm_apply _) rfl
           continuous_toFun := ?_
           continuous_invFun := ?_ }
  · apply Continuous.prodMk _ continuous_snd
    simp only [canonicalFlowDiffeomorph_apply]
    exact hΦ.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  · apply Continuous.prodMk _ continuous_snd
    simp only [canonicalFlowDiffeomorph_symm_apply]
    exact hΦ.comp ((continuous_subtype_val.comp continuous_snd).neg.prodMk continuous_fst)

end BryantBlueprint.SphericalEnd

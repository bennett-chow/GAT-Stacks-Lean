/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.C2ExpectationDerivative
import RicciFlow.Analysis.Manifold.SpatialJetContinuity
import RicciFlow.Geometry.Operator.FiniteSpatialFamily

/-! # Actual residual continuity from exactly two spatial derivatives -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold ChartedSpace
open scoped ContDiff Topology Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open FiniteCovariantComponents
open RicciFlow.Geometry.Operator
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- The forward residual is jointly continuous on the open time interval
under the original coordinate C2,1 hypotheses, without mixed derivatives. -/
theorem continuousOn_heatTestResidual_open
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (htb : t ≤ b)
    {w dw : ℝ → M → ℝ}
    (hdw : ContinuousOn (Function.uncurry dw) (Ioo s t ×ˢ univ))
    (hsp : ∀ q ∈ Ioo s t, ContMDiff I 𝓘(ℝ, ℝ) 2 (w q))
    (hjet : HasContinuousSpatialJets I 2 (Ioo s t) w) :
    ContinuousOn (Function.uncurry (heatTestResidual g w dw)) (Ioo s t ×ˢ univ) := by
  obtain ⟨S, C, hc⟩ := exists_finite_preferred_core_cover (I := I) (M := M)
  have hl := continuousOn_laplacian_of_spatial_observations g isOpen_Ioo
    (hg.contMDiffOn_interior.mono
      (fun p hp => ⟨⟨has.trans_lt hp.1.1, hp.1.2.trans_le htb⟩, hp.2⟩))
    C hc w hsp (hjet.continuousOn_finiteChartJetFamily C hsp)
  exact hdw.sub hl

/-- Continuous extensions of the listed derivatives to the closed slab
make the actual residual continuous through both time faces. -/
theorem continuousOn_heatTestResidual_closed
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (htb : t ≤ b)
    {w dw : ℝ → M → ℝ}
    (hdw : ContinuousOn (Function.uncurry dw) (Icc s t ×ˢ univ))
    (hsp : ∀ q ∈ Icc s t, ContMDiff I 𝓘(ℝ, ℝ) 2 (w q))
    (hjet : HasContinuousSpatialJets I 2 (Icc s t) w) :
    ContinuousOn (Function.uncurry (heatTestResidual g w dw)) (Icc s t ×ˢ univ) := by
  obtain ⟨S, C, hc⟩ := exists_finite_preferred_core_cover (I := I) (M := M)
  have hg' : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b) := hg
  have hl := continuousOn_scalarGenerator_of_chart_observations g (fun _ _ => 0)
    (hg'.contMDiffOn.mono (Set.prod_mono (Icc_subset_Icc has htb) Subset.rfl))
    contMDiffOn_const C hc w hsp (hjet.continuousOn_finiteChartJetFamily C hsp)
  have hl' : ContinuousOn (fun p : ℝ × M => sliceLaplacian g p.1 (w p.1) p.2)
      (Icc s t ×ˢ univ) := by
    apply hl.congr
    intro p _
    simp only [sliceLaplacian, laplacianSubPotential, zero_mul, sub_zero]
  exact hdw.sub hl'

end RicciFlow.Analysis.Heat.Evolving

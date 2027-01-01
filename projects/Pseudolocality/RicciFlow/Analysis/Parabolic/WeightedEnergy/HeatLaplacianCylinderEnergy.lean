/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.HessianTraceEnergy
import RicciFlow.Geometry.Operator.HeatHessianNormContinuity
import RicciFlow.Analysis.Integration.Measure.MovingCompactSetIntegral

/-! # Actual space-time Laplacian energy from Hessian energy -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual time integration preserves the Hessian trace bound on every compact
spatial set and closed interior time window of the original heat solution. -/
theorem heat_laplacian_square_cylinder_le_hessian_energy
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b c d : ℝ} (hflow : IsRicciFlowOn g (Icc a b))
    (hac : a < c) (hcd : c ≤ d) (hdb : d < b) {K : Set M} (hK : IsCompact K)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x) t) :
    (∫ t in c..d, ∫ x in K, (laplacian (LeviCivita (g t)) (g t) (u t) x) ^ 2
      ∂riemannianVolumeMeasure I M (g t)) ≤
      (Module.finrank ℝ E : ℝ) * (∫ t in c..d, ∫ x in K,
        chartHessFrobeniusSq (g t) (u t) x ∂riemannianVolumeMeasure I M (g t)) := by
  have hsub : Icc c d ⊆ Ioo a b := fun t ht => ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
  have hg := hflow.metric_local_extension.contMDiffOn.mono
    (prod_mono_left Ioo_subset_Icc_self)
  have hclosed := hflow.metric_local_extension.mono (hsub.trans Ioo_subset_Icc_self)
  have hLap := (RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed
    g hg hu).continuousOn
  have hHess := RicciFlow.Geometry.Operator.continuousOn_heat_hessianFrobeniusSq g hflow u hu heq
  have hL : ContinuousOn (fun t => ∫ x in K,
      (laplacian (LeviCivita (g t)) (g t) (u t) x) ^ 2
      ∂riemannianVolumeMeasure I M (g t)) (Icc c d) :=
    Integration.Measure.continuousOn_setIntegral_moving_volume_compact hclosed isCompact_Icc q hK
      ((hLap.pow 2).mono (prod_mono hsub (subset_univ K)))
  have hH : ContinuousOn (fun t => ∫ x in K, chartHessFrobeniusSq (g t) (u t) x
      ∂riemannianVolumeMeasure I M (g t)) (Icc c d) :=
    Integration.Measure.continuousOn_setIntegral_moving_volume_compact hclosed isCompact_Icc q hK
      (hHess.mono (prod_mono hsub (subset_univ K)))
  have hiL := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hcd).2
    hL.integrableOn_Icc
  have hiH := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hcd).2
    hH.integrableOn_Icc
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hcd hiL (hiH.const_mul _)
  intro t ht
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨hsub ht, mem_univ y⟩)
  exact (compact_laplacian_square_le_hessian_energy (g t) hs hK).2.2

end RicciFlow.Analysis.Parabolic

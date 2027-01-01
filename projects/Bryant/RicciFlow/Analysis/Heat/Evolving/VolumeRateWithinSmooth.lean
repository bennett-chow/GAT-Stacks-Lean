/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Analysis.Integration.Measure.VolumeRateSmooth

/-!
# The original endpoint volume rate on a smooth coefficient collar

The canonical within-time rate on the original closed interval equals the
actual half-trace even at its endpoints, when the actual metric coefficients
are smooth on an open neighborhood of that same interval.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Curvature
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Actual open coefficient smoothness identifies the original endpoint-safe
volume rate with the actual half metric trace at every closed-slab time. -/
theorem volumeRateWithin_eq_half_trace_of_smooth_collar
    (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b t : ℝ} (hab : a < b) (hKJ : Icc a b ⊆ J) (ht : t ∈ Icc a b) (x : M) :
    volumeRateWithin g a b t x = (1 / 2 : ℝ) * traceTimeDerivMetric I g t x := by
  have hd (i j : Fin (Module.finrank ℝ E)) :
      DifferentiableAt ℝ (fun r => chartGramMatrix (g r) x x i j) t := by
    have hs := (chartGramMatrix_joint_contMDiffOn g J hg x i j).comp
      (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun r hr => ⟨hr, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x⟩)
    exact ((hs.contDiffOn.differentiableOn (by simp)) t (hKJ ht)).differentiableAt
      (hJ.mem_nhds (hKJ ht))
  unfold volumeRateWithin traceTimeDerivMetric
  congr 3
  funext i j
  exact (hd i j).derivWithin (uniqueDiffOn_Icc hab t ht)

end RicciFlow.Analysis.Heat.Evolving

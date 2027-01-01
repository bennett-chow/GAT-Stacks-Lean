/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.Nash
import RicciFlow.Analysis.Heat.Evolving.KernelUniqueness
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity
import DifferentialGeometry.Geometry.Metric.Family.Continuity

/-! # Nash continuity through actual source time endpoints

Only the source's continuous metric coefficients on its carrier are used for
the moving earlier-time Riemannian volume. Kernel continuity is taken on its
actual supplied slab. No smooth extension of an endpoint metric is required.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option maxHeartbeats 800000 in
-- The varying-volume integral over the nested parameter space needs extra elaboration.
/-- Both positive-gap kernel times and the pole may vary through the actual
slab faces. The earlier metric needs only the original source carrier's
continuity, which is supplied by `IsSolutionOn.smoothMetric`. -/
theorem pointedNashEntropy_continuousOn_parameters_of_metricFamilySmoothOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b : ℝ}
    (hg : MetricFamilySmoothOn D g) (hK : IsEvolvingHeatKernel g a b K) :
    ContinuousOn
      (fun q : (ℝ × ℝ) × M => pointedNashEntropy g K q.1.1 q.1.2 q.2)
      {q | q.1.1 ∈ D.carrier ∧ a ≤ q.1.1 ∧ q.1.1 < q.1.2 ∧ q.1.2 ≤ b} := by
  let J : Set ((ℝ × ℝ) × M) :=
    {q | q.1.1 ∈ D.carrier ∧ a ≤ q.1.1 ∧ q.1.1 < q.1.2 ∧ q.1.2 ≤ b}
  have hk : ContinuousOn
      (fun q : ((ℝ × ℝ) × M) × M => K q.1.2 q.1.1.2 q.2 q.1.1.1) (J ×ˢ univ) :=
    hK.smooth.continuousOn.comp
      ((continuous_fst.fst.snd.prodMk continuous_fst.snd).prodMk
        (continuous_fst.fst.fst.prodMk continuous_snd)).continuousOn
      (fun q hq => hq.1.2)
  have hp (q : ((ℝ × ℝ) × M) × M) (hq : q ∈ J ×ˢ univ) :
      0 < K q.1.2 q.1.1.2 q.2 q.1.1.1 :=
    hK.positive _ _ hq.1.2.1 hq.1.2.2.1 hq.1.2.2.2 _ _
  have hm (α : M) (i j : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun q : ((ℝ × ℝ) × M) × M => chartGramMatrix (g q.1.1.1) α q.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    (hg.chartGramMatrix_continuousOn_carrier α i j).comp
      (continuous_fst.fst.fst.prodMk continuous_snd).continuousOn
      (fun q hq => ⟨hq.1.1, hq.2⟩)
  have hi := continuousOn_integral_riemannianVolumeMeasure_of_compact_support
    (fun q : (ℝ × ℝ) × M => g q.1.1) hm
    (fun q y => K q.2 q.1.2 y q.1.1 * Real.log (K q.2 q.1.2 y q.1.1))
    (hk.mul (hk.log (fun q hq => (hp q hq).ne'))) isCompact_univ
    (fun _ _ y hy => (hy (mem_univ y)).elim)
  have hl : ContinuousOn
      (fun q : (ℝ × ℝ) × M => Real.log (4 * Real.pi * (q.1.2 - q.1.1))) J := by
    apply (show Continuous (fun q : (ℝ × ℝ) × M =>
      4 * Real.pi * (q.1.2 - q.1.1)) from by fun_prop).continuousOn.log
    intro q hq
    exact (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hq.2.2.1)).ne'
  exact (hi.neg.sub (continuousOn_const.mul hl)).sub continuousOn_const

end RicciFlow.Bamler.Entropy

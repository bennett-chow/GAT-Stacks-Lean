/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashComparison

/-! # Joint continuity in the original reference time, pole time and pole

This is a positive-gap theorem for an arbitrary locally smooth compact metric
family. The earlier Riemannian volume varies with the original reference time.
Both outer slab endpoints are included, but the diagonal is excluded.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option maxHeartbeats 800000 in
-- The nested parameter space and variable-volume integral require more elaboration.
/-- Joint positive-gap continuity of the canonical Nash entropy, allowing
both the original reference and pole time to vary through their slab faces. -/
theorem pointedNashEntropy_continuousOn_parameters
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b) :
    ContinuousOn
      (fun q : (ℝ × ℝ) × M => pointedNashEntropy g K q.1.1 q.1.2 q.2)
      {q | a ≤ q.1.1 ∧ q.1.1 < q.1.2 ∧ q.1.2 ≤ b} := by
  let J : Set ((ℝ × ℝ) × M) := {q | a ≤ q.1.1 ∧ q.1.1 < q.1.2 ∧ q.1.2 ≤ b}
  have hk : ContinuousOn
      (fun q : ((ℝ × ℝ) × M) × M => K q.1.2 q.1.1.2 q.2 q.1.1.1) (J ×ˢ univ) :=
    hK.smooth.contMDiffOn.continuousOn.comp
      ((continuous_fst.fst.snd.prodMk continuous_fst.snd).prodMk
        (continuous_fst.fst.fst.prodMk continuous_snd)).continuousOn
      (fun q hq => hq.1)
  have hp (q : ((ℝ × ℝ) × M) × M) (hq : q ∈ J ×ˢ univ) :
      0 < K q.1.2 q.1.1.2 q.2 q.1.1.1 :=
    hK.positive _ _ hq.1.1 hq.1.2.1 hq.1.2.2 _ _
  have hm (α : M) (i j : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun q : ((ℝ × ℝ) × M) × M => chartGramMatrix (g q.1.1.1) α q.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).continuousOn.comp
      (continuous_fst.fst.fst.prodMk continuous_snd).continuousOn
      (fun q hq => ⟨⟨hq.1.1, hq.1.2.1.le.trans hq.1.2.2⟩, hq.2⟩)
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
    exact (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hq.2.1)).ne'
  exact (hi.neg.sub (continuousOn_const.mul hl)).sub continuousOn_const

/-- For a fixed positive backward scale, the actual entropy is jointly
continuous in the pole and its later time on every admissible time window. -/
theorem pointedNashEntropy_continuousOn_pole_time
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b c τ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hτ : 0 < τ) (hτc : τ ≤ c - a) :
    ContinuousOn (fun p : ℝ × M => pointedNashEntropy g K (p.1 - τ) p.1 p.2)
      (Icc c b ×ˢ univ) := by
  let f : ℝ × M → (ℝ × ℝ) × M := fun p => ((p.1 - τ, p.1), p.2)
  have hf : Continuous f :=
    ((continuous_fst.sub continuous_const).prodMk continuous_fst).prodMk continuous_snd
  have hmaps : MapsTo f (Icc c b ×ˢ (univ : Set M))
      {q | a ≤ q.1.1 ∧ q.1.1 < q.1.2 ∧ q.1.2 ≤ b} := by
    intro p hp
    exact ⟨by dsimp [f]; linarith [hp.1.1], by dsimp [f]; linarith, hp.1.2⟩
  exact (pointedNashEntropy_continuousOn_parameters hK hg).comp
    (f := f) hf.continuousOn hmaps

end RicciFlow.Bamler.Entropy

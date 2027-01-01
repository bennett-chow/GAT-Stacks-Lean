/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Completion
import DifferentialGeometry.Geometry.Metric.CurveEnergy
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import RicciFlow.Geometry.Flow.RicciFlow.NativeSliceHessian

/-! # Trace control on regular metric chords -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- Use the same metric, map and pole on a chord contained in S.
The trace majorant need only be continuous on S. -/
def nativeTraceChordContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type*} [TopologicalSpace W] [ChartedSpace V W] [IsManifold 𝓘(ℝ, V) ∞ W]
    [RegularSpace W] [PreconnectedSpace W] (h : SmoothRiemannianMetric 𝓘(ℝ, V) W)
    (F : E → W),
    let : PseudoMetricSpace W := h.toPseudoMetricSpace
    ∀ (z : Completion W) (u T : E → ℝ) (S : Set E), ContinuousOn T S →
      (∀ x ∈ S, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 F x ∧ u x = dist z (F x : Completion W) ∧
        ∀ d : E, let Y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x d
                 h.inner (F x) Y Y ≤ ‖d‖ ^ 2 * T x) →
      ∀ p q : E, (∀ t ∈ Icc (0 : ℝ) 1, p + t • (q - p) ∈ S) →
        (u q - u p) ^ 2 ≤ ‖q - p‖ ^ 2 * ∫ t in Icc (0 : ℝ) 1, T (p + t • (q - p))

/-- Estimate only along the compact chord. The pointwise
velocity bound is integrated with respect to the real parameter. -/
theorem native_trace_chord : nativeTraceChordContract := by
  intro E _ _ V _ _ W _ _ _ _ _ h F _ z u T S hc hF p q hreg
  let x := fun t : ℝ => p + t • (q - p)
  have hline : MapsTo x (Icc (0 : ℝ) 1) S := hreg
  have htc : ContinuousOn (fun t => T (x t)) (Icc 0 1) :=
    hc.comp (by unfold x; fun_prop) hline
  have htr : IntegrableOn (fun t => T (x t)) (Icc 0 1) volume :=
    htc.integrableOn_compact isCompact_Icc
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 F (x t) :=
    fun t ht => (hF _ (hline ht)).1
  obtain ⟨he, hb⟩ := native_metric_chord h F p q hm
  have hp : p ∈ S := by simpa using hreg 0 (left_mem_Icc.mpr zero_le_one)
  have hq : q ∈ S := by simpa [add_comm p] using hreg 1 (right_mem_Icc.mpr zero_le_one)
  rw [(hF q hq).2.1, (hF p hp).2.1]
  refine (hb z).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae he (htr.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (hF (x t) (hline ht)).2.2 (q - p)

end DifferentialGeometry.PDE.RicciFlow
end

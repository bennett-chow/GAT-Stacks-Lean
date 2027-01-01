/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMetricChord
import OriginalScaleChordsSources

/-! # Chart approximation of the completion distance -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- Use the chart map and metric on the regular set only. The
observable may be given any measurable extension. The trace
majorant is continuous only on the regular part of the ball. -/
def nativeDistanceApproximationContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (y : E) (r : ℝ) (f : E → ℂ), AnalyticOnNhd ℂ f (Metric.closedBall y r) →
    (∃ p ∈ Metric.ball y r, f p ≠ 0) →
    ∀ (K : Set E) (s : ℝ) (π : Measure E) [IsProbabilityMeasure π],
      let B := Metric.ball y r
      MeasurableSet K → K ⊆ B → 0 < s → π ≪ ρ →
      (∀ᵐ w ∂π, ‖w‖ ≤ 1 ∧ ∀ p ∈ K, p + s • w ∈ B) →
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
        {W : Type*} [TopologicalSpace W] [ChartedSpace V W] [IsManifold 𝓘(ℝ, V) ∞ W]
        [RegularSpace W] [PreconnectedSpace W] (h : SmoothRiemannianMetric 𝓘(ℝ, V) W)
        (F : E → W),
        let : PseudoMetricSpace W := h.toPseudoMetricSpace
        ∀ (z : Completion W) (u T : E → ℝ) (C : ℝ), Measurable u → Measurable T → 0 ≤ C →
        (∀ᵐ x ∂ρ.restrict B, 0 ≤ T x) → IntegrableOn T B ρ →
        ContinuousOn T {x | x ∈ B ∧ f x ≠ 0} →
        (∀ x ∈ B, f x ≠ 0 → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 F x ∧
          u x = dist z (F x : Completion W) ∧
          ∀ d : E, let Y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x d
                   h.inner (F x) Y Y ≤ C * ‖d‖ ^ 2 * T x) →
        let U := fun p => ∫ w, u (p + s • w) ∂π
        IntegrableOn (fun p => (u p - U p) ^ 2) K ρ ∧
        (∫ p in K, (u p - U p) ^ 2 ∂ρ) ≤ C * s ^ 2 * ∫ z in B, T z ∂ρ

/-- The regular locus is used on the segment only. On the compact
image continuity there supplies the trace integral on this chord. -/
theorem native_distance_approximation : nativeDistanceApproximationContract := by
  intro E _ _ _ _ _ ρ _ y r f hf hw K s π _ B hK hk hs hπ ha V _ _ W _ _ _ _ _ h F _
    z u T C hu hT hC ht hi hc hF U
  refine native_chart_approximation ρ y r f hf hw K s π hK hk hs hπ ha u T C hu hT hC ht hi ?_
  intro p q hreg
  let x := fun t : ℝ => p + t • (q - p)
  have hline : MapsTo x (Icc (0 : ℝ) 1) {x | x ∈ B ∧ f x ≠ 0} :=
    fun t ht' => hreg t ht'
  have htc : ContinuousOn (fun t => T (x t)) (Icc 0 1) :=
    hc.comp (by unfold x; fun_prop) hline
  have htr : IntegrableOn (fun t => T (x t)) (Icc 0 1) volume :=
    htc.integrableOn_compact isCompact_Icc
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 F (x t) :=
    fun t ht' => (hF _ (hline ht').1 (hline ht').2).1
  obtain ⟨he, hb⟩ := native_metric_chord h F p q hm
  have hp : p ∈ B ∧ f p ≠ 0 := by
    simpa [B] using hreg 0 (left_mem_Icc.mpr zero_le_one)
  have hq : q ∈ B ∧ f q ≠ 0 := by
    simpa [B, add_comm p] using hreg 1 (right_mem_Icc.mpr zero_le_one)
  rw [(hF q hq.1 hq.2).2.1, (hF p hp.1 hp.2).2.1]
  refine (hb z).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae he (htr.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
  exact (hF (x t) (hline ht').1 (hline ht').2).2.2 (q - p)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_distance_approximation))

end DifferentialGeometry.PDE.RicciFlow
end

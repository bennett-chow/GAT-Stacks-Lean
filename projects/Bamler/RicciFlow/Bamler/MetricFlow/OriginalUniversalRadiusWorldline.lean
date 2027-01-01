/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalUniversalRadiusChartLimits
import RicciFlow.Bamler.MetricFlow.OriginalRadiusWorldlineGlobalization

/-!
# Universal original-radius convergence and genuine worldline estimates

The universal original supported-source law supplies each actual chart's admission
cutoff and pointwise limits to the same radius. The established genuine-worldline
producer then gives the complete squared-time packet with the physical dimensional
constant, including infinity and finite-anchor temporal affine supports.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v w
namespace Bamler.SmoothFlow
open MetricFlow.SmoothConvergence

/-- Universal original-source convergence gives the entire squared-time estimate along
actual strict-past regular-spacetime worldlines. Chart cutoffs and source limits are
derived; the supports are temporal affine functions with their stated orientations. -/
theorem original_radius_worldline_sq_time_of_universal_convergence
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ {A J : Set ℝ} (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
      {ι : Type w} (Q : ι → ConvergenceChart P C J) (R : Pinf.flow.SpaceTime → ℝ≥0∞),
      (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
        ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
          C.PointConvergesWithin
            (fun o => (MetricFlow.SmoothConvergence.extend z xs o).time)
            (fun o => (MetricFlow.SmoothConvergence.extend z xs o).point) ∅ →
          Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
            atTop (𝓝 (R z))) →
      ∀ (hI : Pinf.times.OrdConnected) (hIn : Pinf.times.Nontrivial)
        (hcompat : ∀ φ ψ : Pinf.flow.RegularChart,
          φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
        (U : Set Pinf.flow.SpaceTime),
        IsOpen (U ∩ {z | (z.time : ℝ) < T}) →
        ContinuousOn R {z | (z.time : ℝ) < T} →
        (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T → z ∉ U → R z = 0) →
        (∀ z ∈ U, (z.time : ℝ) < T →
          ∃ a : ι, ∃ p : (Q a).lim.Carrier, ∃ t : (Q a).lim.times,
            (t : ℝ) ∈ interior (Q a).lim.times ∧
              (Q a).lim.toSpaceTime (p, t) = z) →
        ∀ {W : Set ℝ}, W.OrdConnected → W ⊆ Iio T →
          ∀ γ : ℝ → Pinf.flow.regularPart,
            (Pinf.flow.regularPartSpacetime hI hIn hcompat).IsWorldlineOn γ W →
          let r : W → ℝ≥0∞ := fun s => R (γ s).val
          let Cn : ℝ≥0 := ⟨2 * ((n : ℝ) ^ 2 + 1), by positivity⟩
          (∀ s t : W, r s ^ (2 : ℕ) ≤ r t ^ (2 : ℕ) + (Cn : ℝ≥0∞) * edist s t) ∧
          (∀ s t : W, r s = ⊤ ↔ r t = ⊤) ∧
          ∀ s : W, r s ≠ ⊤ →
            (∀ t : W, r t ≠ ⊤) ∧
            LipschitzWith Cn (fun t : W => (r t).toReal ^ (2 : ℕ)) ∧
            (∀ a b : W,
              |(r b).toReal ^ (2 : ℕ) - (r a).toReal ^ (2 : ℕ)| ≤
                (Cn : ℝ) * |(b : ℝ) - (a : ℝ)|) ∧
            ∀ a : W,
              let minus : ℝ → ℝ := fun t => (r a).toReal ^ (2 : ℕ) - (Cn : ℝ) * (t - a)
              let plus : ℝ → ℝ := fun t => (r a).toReal ^ (2 : ℕ) + (Cn : ℝ) * (t - a)
              ContDiff ℝ ∞ minus ∧ ContDiff ℝ ∞ plus ∧
              minus a = (r a).toReal ^ (2 : ℕ) ∧ plus a = (r a).toReal ^ (2 : ℕ) ∧
              HasDerivAt minus (-(Cn : ℝ)) a ∧ HasDerivAt plus (Cn : ℝ) a ∧
              (∀ t : W, t ≤ a → plus t ≤ (r t).toReal ^ (2 : ℕ) ∧
                (r t).toReal ^ (2 : ℕ) ≤ minus t) ∧
              (∀ t : W, a ≤ t → minus t ≤ (r t).toReal ^ (2 : ℕ) ∧
                (r t).toReal ^ (2 : ℕ) ≤ plus t) := by
  intro sources domains P A J C ι Q R hdata
  obtain ⟨N, hadm, hlim⟩ := exists_original_atlas_radius_limits_of_universal_convergence
    S hi hleft hreg hf hK hT pole Pinf C Q R hdata
  exact original_radius_worldline_sq_time_of_chart_limits
    S hi hleft hreg hf hK hT pole Pinf C Q N hadm R (fun a => (hlim a).2.1)

end Bamler.SmoothFlow

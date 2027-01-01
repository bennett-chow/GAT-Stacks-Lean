/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalConvergenceChartRadiusLimit

/-!
# Chart limits of a universally selected original radius

Universal original supported-source convergence identifies each continuous chart limit
with the pullback of the same given radius. Continuity and compact-uniform convergence
are consequences, with the canonical compact ENNReal uniformity retaining infinity.
For a supplied atlas only the admission cutoffs are chosen; no radius or subsequence
is reselected, and the physical source dimension is independent of the chart dimensions.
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

/-- Universal original-radius convergence produces the actual chart admission cutoff,
continuity of the same radius pullback, and pointwise and compact-uniform source limits.
No continuity of the given spacetime radius is assumed. -/
theorem exists_original_chart_radius_limits_of_universal_convergence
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
      (Q : ConvergenceChart P C J) (R : Pinf.flow.SpaceTime → ℝ≥0∞),
      (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
        ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
          C.PointConvergesWithin
            (fun o => (MetricFlow.SmoothConvergence.extend z xs o).time)
            (fun o => (MetricFlow.SmoothConvergence.extend z xs o).point) ∅ →
          Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
            atTop (𝓝 (R z))) →
      ∃ N : ℕ, ∃ hadm : ∀ k, N ≤ k → interior Q.lim.times ⊆ (Q.chart k).openTimes,
        let F : ℕ → (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → ℝ≥0∞ :=
          fun k z => if hk : N ≤ k then
            curvatureRadius (S k)
              ((Q.chart k).slice ⟨z.1, (hadm k hk z.1.2.1).1⟩ (Q.toCarrier k z.2)).val z.1
            else 0
        let e : (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → Pinf.flow.SpaceTime :=
          fun z => Q.lim.toSpaceTime (z.2, ⟨z.1, interior_subset z.1.2.1⟩)
        let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
        Continuous (R ∘ e) ∧
          (∀ z, Tendsto (fun k => F k z) atTop (𝓝 (R (e z)))) ∧
          ∀ K : Set (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier),
            IsCompact K → TendstoUniformlyOn F (R ∘ e) atTop K := by
  intro sources domains P A J C Q R hdata
  obtain ⟨N, hadm, hlimit⟩ := exists_continuous_original_convergence_chart_radius_limit
    S hi hleft hreg hf hK hT pole Pinf C Q {z | (z.time : ℝ) < T} R
      (fun _ hz => subset_closure hz.2) hdata
  refine ⟨N, hadm, ?_⟩
  intro F e
  let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
  obtain ⟨g, hg, _hunique⟩ := hlimit
  have hval (z) : g z = R (e z) := hg.1 z.1.2.2
  have heq : (g : (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → ℝ≥0∞) =
      R ∘ e := funext hval
  refine ⟨?_, fun z => hval z ▸ hg.2.1 z, fun K hK => ?_⟩
  · rw [← heq]
    exact g.continuous
  · exact (hg.2.2 K hK).congr_right (fun z _hz => hval z)

/-- A supplied convergence atlas inherits the same original-radius limits by choosing
only its individual admission cutoffs. There is no uniform atlas cutoff or reindexing. -/
theorem exists_original_atlas_radius_limits_of_universal_convergence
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
      ∃ N : ι → ℕ,
        ∃ hadm : ∀ a k, N a ≤ k → interior (Q a).lim.times ⊆ ((Q a).chart k).openTimes,
          let F : ∀ a, ℕ → (↥(interior (Q a).lim.times ∩ Iio T) ×
              (Q a).lim.Carrier) → ℝ≥0∞ :=
            fun a k z => if hk : N a ≤ k then
              curvatureRadius (S k)
                (((Q a).chart k).slice ⟨z.1, (hadm a k hk z.1.2.1).1⟩
                  ((Q a).toCarrier k z.2)).val z.1
              else 0
          let e : ∀ a, (↥(interior (Q a).lim.times ∩ Iio T) ×
              (Q a).lim.Carrier) → Pinf.flow.SpaceTime :=
            fun a z => (Q a).lim.toSpaceTime (z.2, ⟨z.1, interior_subset z.1.2.1⟩)
          let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
          ∀ a, Continuous (R ∘ e a) ∧
            (∀ z, Tendsto (fun k => F a k z) atTop (𝓝 (R (e a z)))) ∧
            ∀ K : Set (↥(interior (Q a).lim.times ∩ Iio T) × (Q a).lim.Carrier),
              IsCompact K → TendstoUniformlyOn (F a) (R ∘ e a) atTop K := by
  classical
  intro sources domains P A J C ι Q R hdata
  choose N hadm hlimit using fun a =>
    exists_original_chart_radius_limits_of_universal_convergence
      S hi hleft hreg hf hK hT pole Pinf C (Q a) R hdata
  refine ⟨N, hadm, ?_⟩
  intro F e
  let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
  exact fun a => hlimit a

end Bamler.SmoothFlow

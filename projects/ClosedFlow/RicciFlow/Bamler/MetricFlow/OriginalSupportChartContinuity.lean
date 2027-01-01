/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportAmbientRegularChart
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Analysis.Heat.InitialRegularityDischarge
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure
import RicciFlow.Bamler.Regularity.CurvatureRadiusContinuity
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import Mathlib.Topology.LocallyConstant.Basic
/-! # Original support-chart projection and radius continuity
Time-independent transitions identify the original spatial projection along support
chart worldlines. On each admitted closed window below the terminal pole, this gives
joint continuity of the original projection and of the actual extended curvature radius.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u
namespace Bamler.SmoothFlow
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
/-- A support-chart worldline keeps its original spatial point on every admitted
closed time window lying strictly before the terminal pole. -/
theorem original_support_worldline {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {J : Set ℝ}
    (hJ : OrdConnected J) (hleft : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) (hK : IsEvolvingHeatKernelOn g J K)
    {T : ℝ} (hT : IsGreatest J T) (pole : M)
    (φ : (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hf hK).conjugateHeatKernelOfGreatest hT
        pole)).flow.RegularChart)
    {a b : ℝ} (hab : Icc a b ⊆ φ.openTimes) (hbefore : b < T) (p : φ.Carrier)
    (s t : Icc a b) :
    (φ.slice ⟨s, (hab s.2).1⟩ p).val = (φ.slice ⟨t, (hab t.2).1⟩ p).val := by
  let F₀ := metricFlowOfRicciFlowOn hJ hf hK
  let μ := F₀.conjugateHeatKernelOfGreatest hT pole
  let F := (MetricFlowPair.ofConjugateHeatFlowSupport μ).flow
  let ψ := ricciFlowHeatKernelSupportRegularChart hJ hleft hf hK hT pole
  have hF := MetricFlow.transitionsTimeIndependent_of_isHConcentrated
    RicciFlow.Analysis.Heat.localInitialRegularity
    ((isHConcentrated_metricFlowOfRicciFlowOn hJ hf hK).restrictSupport μ)
  let f : Icc a b → M := fun q => (φ.slice ⟨q, (hab q.2).1⟩ p).val
  have hloc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro q
    have hqJ : (q : ℝ) ∈ J := φ.times_subset (hab q.2).1
    have hqT : (q : ℝ) < T := q.2.2.trans_lt hbefore
    have hqψ : (q : ℝ) ∈ ψ.openTimes :=
      ⟨⟨hqJ, hqT⟩, inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hqT))⟩
    obtain ⟨χ, U, hU, V, hV, hmap⟩ := hF φ ψ p (f q) q (hab q.2) hqψ rfl
    have hqV : (q : ℝ) ∈ V := mem_of_mem_nhdsWithin hqJ hV
    have hpU : p ∈ U := mem_of_mem_nhds hU
    have heq : f q = χ p := congrArg (fun z : F.SpaceTime => (show M from z.point.val))
      (hmap p hpU q (hab q.2).1 hqψ.1 hqV)
    have hc : Tendsto (fun r : Icc a b => (r : ℝ)) (𝓝 q) (𝓝[J] (q : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.tendsto q,
        Eventually.of_forall fun r => φ.times_subset (hab r.2).1⟩
    filter_upwards [hc hV] with r hr
    exact (congrArg (fun z : F.SpaceTime => (show M from z.point.val))
      (hmap p hpU r (hab r.2).1 ⟨φ.times_subset (hab r.2).1, r.2.2.trans_lt hbefore⟩ hr)).trans
          heq.symm
  let : PreconnectedSpace (Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact hloc.apply_eq_of_preconnectedSpace s t

/-- The original spatial projection of a support chart is jointly continuous on
an admitted closed time window below the terminal pole. -/
theorem continuous_original_support_chart_projection
    {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {J : Set ℝ}
    (hJ : OrdConnected J) (hleft : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) (hK : IsEvolvingHeatKernelOn g J K)
    {T : ℝ} (hT : IsGreatest J T) (pole : M)
    (φ : (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hf hK).conjugateHeatKernelOfGreatest hT
        pole)).flow.RegularChart)
    {a b : ℝ} (hab : a ≤ b) (hw : Icc a b ⊆ φ.openTimes) (hbefore : b < T) :
    Continuous (fun z : Icc a b × φ.Carrier =>
      (φ.slice ⟨z.1, (hw z.1.2).1⟩ z.2).val) := by
  have hc : Continuous (fun p : φ.Carrier =>
      (φ.slice ⟨a, (hw ⟨le_rfl, hab⟩).1⟩ p).val) :=
    continuous_subtype_val.comp (φ.continuous_slice _)
  apply (hc.comp continuous_snd).congr
  intro z
  exact original_support_worldline hJ hleft hf hK hT pole φ hw hbefore z.2
    ⟨a, le_rfl, hab⟩ z.1

/-- The actual original extended curvature radius is jointly continuous in support
chart coordinates on every nondegenerate admitted closed window below the pole. -/
theorem continuous_original_support_chart_curvatureRadius
    {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓡 n) (M := M) D)
    (hi : OrdConnected D.carrier) (hleft : ∀ t ∈ D.carrier, ∃ s ∈ D.carrier, s < t)
    (hreg : interior D.carrier ⊆ D.regular)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T : ℝ} (hT : IsGreatest D.carrier T) (pole : M)
    (φ : (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hi hf hK).conjugateHeatKernelOfGreatest hT
        pole)).flow.RegularChart)
    {a b : ℝ} (hab : a < b) (hw : Icc a b ⊆ φ.openTimes) (hbefore : b < T) :
    Continuous (fun z : Icc a b × φ.Carrier =>
      curvatureRadius S (φ.slice ⟨z.1, (hw z.1.2).1⟩ z.2).val z.1) := by
  have hS : IsSolutionOn S := hf.isSolutionOn_of_ordConnected hi hab
    (fun t ht => φ.times_subset (hw ht).1)
  have hc := continuous_original_support_chart_projection hi hleft hf hK hT pole φ
    hab.le hw hbefore
  exact (continuousOn_curvatureRadius S hS hi hreg).comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk hc)
    (fun z => ⟨φ.times_subset (hw z.1.2).1, mem_univ _⟩)

end Bamler.SmoothFlow

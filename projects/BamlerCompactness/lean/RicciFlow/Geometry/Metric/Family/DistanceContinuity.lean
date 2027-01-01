/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
import RicciFlow.Geometry.Metric.Family.Extension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
import DifferentialGeometry.Geometry.Metric.Family.TimeDerivative
import DifferentialGeometry.Geometry.Metric.Family.Comparison
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! # Joint closed-slab distance continuity from actual compact metric-family bounds.
Only metric coefficients are extended; no evolution equation is extended. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open scoped Topology ContDiff
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
namespace DifferentialGeometry
open Geometry.Curvature
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RegularSpace M] [PreconnectedSpace M]

theorem continuousOn_riemannianDist_of_exp_comparison
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} {C : ℝ}
    (hcmp : ∀ s ∈ J, ∀ t ∈ J, ∀ x y,
      riemannianEDistOf (g s) x y ≤ ENNReal.ofReal (Real.exp (C * |s - t|)) *
        riemannianEDistOf (g t) x y) :
    ContinuousOn (fun p : ℝ × M × M =>
      (riemannianEDistOf (g p.1) p.2.1 p.2.2).toReal) (J ×ˢ univ) := by
  have hr (s : ℝ) (hs : s ∈ J) (t : ℝ) (ht : t ∈ J) (x y : M) :
      (riemannianEDistOf (g s) x y).toReal ≤ Real.exp (C * |s - t|) *
        (riemannianEDistOf (g t) x y).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top (g t) x y))
      (hcmp s hs t ht x y)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  intro p hp
  have hfix : Continuous (fun q : ℝ × M × M =>
      (riemannianEDistOf (g p.1) q.2.1 q.2.2).toReal) := by
    let : PseudoMetricSpace M := (g p.1).toPseudoMetricSpace
    exact continuous_snd.fst.dist continuous_snd.snd
  have hexp : Continuous (fun q : ℝ × M × M => Real.exp (C * |q.1 - p.1|)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const).abs)
  have hlow : Continuous (fun q : ℝ × M × M =>
      (riemannianEDistOf (g p.1) q.2.1 q.2.2).toReal / Real.exp (C * |q.1 - p.1|)) :=
    hfix.div hexp (fun _ => (Real.exp_pos _).ne')
  have hup : Continuous (fun q : ℝ × M × M => Real.exp (C * |q.1 - p.1|) *
      (riemannianEDistOf (g p.1) q.2.1 q.2.2).toReal) := hexp.mul hfix
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun q : ℝ × M × M =>
      (riemannianEDistOf (g p.1) q.2.1 q.2.2).toReal / Real.exp (C * |q.1 - p.1|))
    (h := fun q : ℝ × M × M => Real.exp (C * |q.1 - p.1|) *
      (riemannianEDistOf (g p.1) q.2.1 q.2.2).toReal)
  · simpa only [sub_self, abs_zero, mul_zero, Real.exp_zero, div_one] using
      (hlow.continuousAt (x := p)).tendsto.mono_left
        (show 𝓝[J ×ˢ univ] p ≤ 𝓝 p from nhdsWithin_le_nhds)
  · simpa only [Pi.mul_apply, sub_self, abs_zero, mul_zero, Real.exp_zero, one_mul] using
      (hup.continuousAt (x := p)).tendsto.mono_left
        (show 𝓝[J ×ˢ univ] p ≤ 𝓝 p from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with q hq
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    simpa only [abs_sub_comm, mul_comm] using hr p.1 hp.1 q.1 hq.1 q.2.1 q.2.2
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact hr q.1 hq.1 p.1 hp.1 q.2.1 q.2.2
end DifferentialGeometry

namespace RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Geometry.Curvature
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem MetricFamilyLocallySmoothOn.exists_distance_time_exp_comparison
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x y,
      riemannianEDistOf (g s) x y ≤ ENNReal.ofReal (Real.exp (C * |s - t|)) *
        riemannianEDistOf (g t) x y := by
  obtain ⟨ε,hε,G,hG,hEq⟩ :=
    DifferentialGeometry.Geometry.Riemannian.exists_contMDiffOn_metric_family_extension
      a b hab g hg
  let D := RealTimeInterval.openInterval (a-ε) (b+ε) a ⟨by linarith,by linarith⟩
  have hGS : MetricFamilySmoothOn D G := metricFamilySmoothOn_of_contMDiffOn D G hG
  have hreg : Icc a b ⊆ D.regular := fun r hr => ⟨by linarith [hr.1],
    by linarith [hr.2]⟩
  obtain ⟨C,hC,hbound⟩ := hGS.exists_inner_time_deriv_bound isCompact_Icc hreg
  refine ⟨C/2,by positivity,fun s hs t ht x y => ?_⟩
  have hderiv : ∀ r ∈ Icc a b, ∀ z : M, ∀ v : TangentSpace I z,
      ∃ d : ℝ, HasDerivWithinAt (fun q => (G q).inner z v v) d (Icc a b) r ∧
        |d| ≤ C * (G r).inner z v v := by
    intro r hr z v
    exact ⟨_,(hGS.hasDerivAt_inner (hreg hr) z v v).hasDerivWithinAt,hbound r hr z v⟩
  simpa only [hEq s hs,hEq t ht] using
    riemannianEDistOf_le_exp_mul_of_abs_deriv_le G hderiv hs ht x y

theorem MetricFamilyLocallySmoothOn.continuousOn_distance
    [PreconnectedSpace M] {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a ≤ b) :
    ContinuousOn (fun p : ℝ × M × M =>
      (riemannianEDistOf (g p.1) p.2.1 p.2.2).toReal) (Icc a b ×ˢ univ) := by
  obtain ⟨C,_,hC⟩ := hg.exists_distance_time_exp_comparison hab
  exact continuousOn_riemannianDist_of_exp_comparison g hC
end RicciFlow.Analysis.Heat.Evolving

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Distance.RicciMetricGerm
import RicciFlow.Geometry.Metric.Family.DistanceContinuity
import RicciFlow.Analysis.Parabolic.QuarticBarrier
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
import DifferentialGeometry.Geometry.Metric.Family.TimeDerivative

/-!
# Original-slice distance cutoffs in dimension-one super-Ricci flow

Ricci vanishes in dimension one. The interior super-Ricci inequality therefore
extends to the actual smooth metric germ at both closed time faces. The SAME
Calabi upper support gives a quartic heat barrier without any upper bound on
metric expansion or containment in a fixed terminal ball.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.MetricFamily
open DifferentialGeometry.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open scoped Topology ContDiff

namespace RicciFlow.Geometry.Flow.SuperRicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [CompactSpace M] in
private theorem ricci_zero (g : SmoothRiemannianMetric I M)
    (hn : Module.finrank ℝ E = 1) (x : M) (v w : TangentSpace I x) :
    ricciTensor g x v w = 0 := by
  have he : ricciEndo g x v w = 0 := by
    ext z
    exact riemannOp_eq_zero_of_finrank_le_one (LeviCivita g) (by omega) x z v w
  rw [ricciTensor_apply, he, map_zero]

private theorem exists_metric_germ_nonneg_deriv
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hab : a < b) (hn : Module.finrank ℝ E = 1)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ x (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun s => (g s).inner x v v) t) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℝ → SmoothRiemannianMetric I M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun p : ℝ × M => (⟨p.2, (G p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
        (Ioo (a-ε) (b+ε) ×ˢ univ) ∧
      (∀ t ∈ Icc a b, G t = g t) ∧
      ∀ t ∈ Icc a b, ∀ x (v : TangentSpace I x),
        0 ≤ deriv (fun s => (G s).inner x v v) t := by
  obtain ⟨ε, hε, G, hG, hEq⟩ := exists_contMDiffOn_metric_family_extension a b hab.le g hg
  refine ⟨ε, hε, G, hG, hEq, ?_⟩
  let DG := RealTimeInterval.openInterval (a-ε) (b+ε) a ⟨by linarith, by linarith⟩
  have hGS : MetricFamilySmoothOn DG G := metricFamilySmoothOn_of_contMDiffOn DG G hG
  have hsub : Icc a b ⊆ DG.regular := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  intro t ht x v
  have hc : ContinuousOn (fun s => deriv (fun r => (G r).inner x v v) s)
      (closure (Ioo a b)) := by
    rw [closure_Ioo hab.ne]
    exact ((hGS.coeff x v v).deriv_of_isOpen DG.regular_isOpen
      (m := 0) (by simp)).continuousOn.mono hsub
  apply le_on_closure (s := Ioo a b) (f := fun _ => (0 : ℝ))
    (g := fun s => deriv (fun r => (G r).inner x v v) s) ?_ continuousOn_const hc
    (by simpa only [closure_Ioo hab.ne] using ht)
  intro s hs
  have he : (fun r => (G r).inner x v v) =ᶠ[𝓝 s] (fun r => (g r).inner x v v) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    rw [hEq r ⟨hr.1.le, hr.2.le⟩]
  rw [he.deriv_eq]
  simpa only [ricci_zero (g s) hn x v v, mul_zero] using hSR s hs x v

/-- Joint upper support of the actual distance on the closed slab, with nonnegative
heat operator and unit gradient, derived from dimension-one super-Ricci geometry. -/
theorem exists_joint_distance_upper_support_Icc_of_finrank_eq_one
    [NeZero (Module.finrank ℝ E)]
    {g : ℝ → SmoothRiemannianMetric I M} {a b t R : ℝ}
    (hab : a < b) (hn : Module.finrank ℝ E = 1)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ s ∈ Ioo a b, ∀ y (v : TangentSpace I y),
      -2 * ricciTensor (g s) y v v ≤ deriv (fun q => (g q).inner y v v) s)
    (ht : t ∈ Icc a b) (O : M) (hR : 0 < R)
    (x : M) (hx : R ≤ (riemannianEDistOf (g t) O x).toReal) :
    ∃ ρ : ℝ → M → ℝ,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => ρ z.1 z.2) (t, x) ∧
      ρ t x = (riemannianEDistOf (g t) O x).toReal ∧
      (g t).inner x (gradientFun (g t) (ρ t) x) (gradientFun (g t) (ρ t) x) = 1 ∧
      0 ≤ heatOperator g ρ t x ∧
      (∀ᶠ z : ℝ × M in 𝓝[{z | z.1 ∈ Icc a b}] (t, x),
        (riemannianEDistOf (g z.1) O z.2).toReal ≤ ρ z.1 z.2) := by
  obtain ⟨ε, hε, G, hG, hEq, hnonneg⟩ := exists_metric_germ_nonneg_deriv hab hn hg hSR
  have hGt : t ∈ Ioo (a-ε) (b+ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨ρ, hjoint, hcontact, hpos, hupper, _, _, _, _, hunit, hbound⟩ :=
    exists_joint_distance_upper_support_of_ricci_le_on_ball_of_super_ricci_at
        G isOpen_Ioo hG hGt
        (fun y v => by simpa only [ricci_zero (G t) hn y v v, mul_zero]
          using hnonneg t ht y v)
        (RiemannianMetricComplete.of_compact (G t)) O hR (K := 0) le_rfl
        (fun y _ v => by simp only [ricci_zero (G t) hn y v v, zero_mul, le_refl]) x
        (by simpa only [hEq t ht] using hx)
  refine ⟨ρ, hjoint, ?_, ?_, ?_, ?_⟩
  · simpa only [hEq t ht] using hcontact
  · simpa only [hEq t ht] using hunit
  · simpa [hn, hEq t ht, DifferentialGeometry.Analysis.Parabolic.heatOperator] using hbound
  · have hsnd : Tendsto (Prod.snd : ℝ × M → M)
        (𝓝[{z | z.1 ∈ Icc a b}] (t, x)) (𝓝 x) :=
      continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds
    filter_upwards [hsnd.eventually hupper, self_mem_nhdsWithin] with z hz htime
    have hh := hz z.1
    rw [hEq z.1 htime] at hh
    exact ENNReal.toReal_le_of_le_ofReal (hpos z.1 z.2) hh

/-- The explicit moving-distance cutoff is an actual barrier and viscosity
subsolution at BOTH time faces. Its support is measured at its current slice. -/
theorem distance_quarticCutoff_barrier_subsolution_of_finrank_eq_one
    [NeZero (Module.finrank ℝ E)] [PreconnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {a b r : ℝ}
    (hab : a < b) (hn : Module.finrank ℝ E = 1)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ s ∈ Ioo a b, ∀ y (v : TangentSpace I y),
      -2 * ricciTensor (g s) y v v ≤ deriv (fun q => (g q).inner y v v) s)
    (O : M) (hr : 0 < r) :
    let u := fun s y => Real.exp (-(9 / (2*r^2))*(s-a)) *
      Real.quarticCutoff (((riemannianEDistOf (g s) O y).toReal-r)/r)
    ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ) ∧
      IsBarrierHeatSubsolutionOn g u a b ∧ IsViscosityHeatSubsolutionOn g u a b := by
  let d := fun s y => (riemannianEDistOf (g s) O y).toReal
  have hd : ContinuousOn (fun p : ℝ × M => d p.1 p.2) (Icc a b ×ˢ univ) :=
    (hg.continuousOn_distance hab.le).comp (f := fun p : ℝ × M => (p.1,O,p.2))
      (by fun_prop) (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hb := isBarrierHeatSubsolutionOn_quarticCutoff g d hr (B := 0) le_rfl hd
    (fun t ht x hx _ => by
      simpa only [neg_zero] using
        exists_joint_distance_upper_support_Icc_of_finrank_eq_one hab hn hg hSR ht O hr x hx)
  have hc : (0*r+3)^2/(2*r^2) = 9/(2*r^2) := by ring
  rw [hc] at hb
  refine ⟨?_, hb, hb.isViscosityHeatSubsolutionOn⟩
  apply ContinuousOn.mul (by fun_prop)
  exact Real.continuous_quarticCutoff.comp_continuousOn
    ((hd.sub continuousOn_const).div_const r)

end RicciFlow.Geometry.Flow.SuperRicciFlow

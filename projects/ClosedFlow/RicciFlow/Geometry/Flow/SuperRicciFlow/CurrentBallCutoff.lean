/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.SuperRicciFlow.MetricGerm
import RicciFlow.Geometry.Comparison.Distance.RicciMetricGerm
import RicciFlow.Geometry.Metric.Family.DistanceContinuity
import RicciFlow.Analysis.Parabolic.QuarticBarrier

/-!
# Heat cutoffs from super-Ricci control on current metric balls

The same joint Calabi support is transferred from an actual smooth metric germ
to both closed time faces. Current-ball Ricci control then gives a genuine
open-C2 lower barrier for the explicit quartic cutoff. No fixed-terminal-ball
containment or upper bound on metric expansion is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open scoped Topology ContDiff

namespace RicciFlow.Geometry.Flow.SuperRicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- One actual joint distance upper support, with unit gradient and the
super-Ricci heat bound, relative to the entire original closed slab. -/
theorem exists_joint_distance_upper_support_Icc_of_ricci_le_on_ball
    {g : ℝ → SmoothRiemannianMetric I M} {a b t R k : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ s ∈ Ioo a b, ∀ y (v : TangentSpace I y),
      -2 * ricciTensor (g s) y v v ≤ deriv (fun q => (g q).inner y v v) s)
    (ht : t ∈ Icc a b) (O : M) (hR : 0 < R) (hk : 0 ≤ k)
    (hRic : ∀ y : M, riemannianEDistOf (g t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (g t) y v v ≤ k * (g t).inner y v v)
    (x : M) (hx : R ≤ (riemannianEDistOf (g t) O x).toReal) :
    ∃ ρ : ℝ → M → ℝ,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => ρ z.1 z.2) (t, x) ∧
      ρ t x = (riemannianEDistOf (g t) O x).toReal ∧
      (g t).inner x (gradientFun (g t) (ρ t) x) (gradientFun (g t) (ρ t) x) = 1 ∧
      -(2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R +
        k * R) ≤ heatOperator g ρ t x ∧
      (∀ᶠ z : ℝ × M in 𝓝[{z | z.1 ∈ Icc a b}] (t, x),
        (riemannianEDistOf (g z.1) O z.2).toReal ≤ ρ z.1 z.2) := by
  obtain ⟨ε, hε, G, hG, hEq, hGSR⟩ := exists_metric_germ_super_ricci_Icc hab hg hSR
  have hGt : t ∈ Ioo (a - ε) (b + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨ρ, hjoint, hcontact, hpos, hupper, _, _, _, _, hunit, hbound⟩ :=
    MetricFamily.exists_joint_distance_upper_support_of_ricci_le_on_ball_of_super_ricci_at
      G isOpen_Ioo hG hGt (hGSR t ht) (RiemannianMetricComplete.of_compact (G t))
      O hR hk (by simpa only [hEq t ht] using hRic) x
      (by simpa only [hEq t ht] using hx)
  refine ⟨ρ, hjoint, ?_, ?_, ?_, ?_⟩
  · simpa only [hEq t ht] using hcontact
  · simpa only [hEq t ht] using hunit
  · simpa only [DifferentialGeometry.Analysis.Parabolic.heatOperator, hEq t ht] using hbound
  · have hsnd : Tendsto (Prod.snd : ℝ × M → M)
        (𝓝[{z | z.1 ∈ Icc a b}] (t, x)) (𝓝 x) :=
      continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds
    filter_upwards [hsnd.eventually hupper, self_mem_nhdsWithin] with z hz htime
    have hh := hz z.1
    rw [hEq z.1 htime] at hh
    exact ENNReal.toReal_le_of_le_ofReal (hpos z.1 z.2) hh

variable [PreconnectedSpace M]

/-- The explicit current-distance cutoff has genuine closed-slab barriers and
their past-viscosity consequence, including the terminal time. -/
theorem distance_quarticCutoff_barrier_subsolution
    {g : ℝ → SmoothRiemannianMetric I M} {a b R A w k : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ s ∈ Ioo a b, ∀ y (v : TangentSpace I y),
      -2 * ricciTensor (g s) y v v ≤ deriv (fun q => (g q).inner y v v) s)
    (O : M) (hR : 0 < R) (hRA : R ≤ A) (hw : 0 < w) (hk : 0 ≤ k)
    (hRic : ∀ t ∈ Icc a b, ∀ y : M,
      riemannianEDistOf (g t) O y < ENNReal.ofReal R →
        ∀ v : TangentSpace I y, ricciTensor (g t) y v v ≤ k * (g t).inner y v v) :
    let B := 2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R + k * R
    let C := (B * w + 3) ^ 2 / (2 * w ^ 2)
    let u := fun s y => Real.exp (-C * (s - a)) *
      Real.quarticCutoff (((riemannianEDistOf (g s) O y).toReal - A) / w)
    ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ) ∧
      IsBarrierHeatSubsolutionOn g u a b ∧ IsViscosityHeatSubsolutionOn g u a b := by
  let B := 2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R + k * R
  have hn : 0 ≤ (Module.finrank ℝ E - 1 : ℝ) := by
    have hn : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
    have hn' : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    linarith
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let d := fun s y => (riemannianEDistOf (g s) O y).toReal
  have hd : ContinuousOn (fun p : ℝ × M => d p.1 p.2) (Icc a b ×ˢ univ) :=
    (hg.continuousOn_distance hab.le).comp (f := fun p : ℝ × M => (p.1, O, p.2))
      (by fun_prop) (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hbar := isBarrierHeatSubsolutionOn_quarticCutoff g d hw hB hd
    (fun t ht x hx _ =>
      exists_joint_distance_upper_support_Icc_of_ricci_le_on_ball hab hg hSR ht
        O hR hk (hRic t ht) x (hRA.trans hx))
  refine ⟨?_, hbar, hbar.isViscosityHeatSubsolutionOn⟩
  apply ContinuousOn.mul (by fun_prop)
  exact Real.continuous_quarticCutoff.comp_continuousOn
    ((hd.sub continuousOn_const).div_const w)

end RicciFlow.Geometry.Flow.SuperRicciFlow

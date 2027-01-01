/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Kernel.EuclideanEvolution
import RicciFlow.Analysis.Heat.Kernel.EuclideanEquation
import RicciFlow.MeasureTheory.Integral.DiracConcentration
import RicciFlow.MeasureTheory.Integral.RealDensity
import RicciFlow.MeasureTheory.MetricVarianceComparison
import RicciFlow.MeasureTheory.WassersteinOne.Topology
import RicciFlow.Geometry.Flow.RicciFlow.KernelHeatUniqueness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.GaussianBounds

/-! # Euclidean Gaussian identification from an actual probability trace

A nonnegative classical heat density on a finite positive-time interval is the
standard Gaussian if its actual density probabilities converge weakly to a Dirac
mass and it is bounded on each closed positive-time slab. The proof first uses
complete Euclidean bounded uniqueness on a positive slab, then lets the initial
face tend to zero. No entropy hypothesis or Gaussian conclusion is an input.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Flow
open scoped Topology ContDiff Manifold RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

private theorem eq_heatSup_of_bounded_classical
    {w : ℝ → V → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ univ))
    (hsp : ∀ t ∈ Icc a b, ContDiff ℝ 2 (w t))
    (heq : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun r => w r x) (Laplacian.laplacian (w t) x) t)
    {B : ℝ} (hB : ∀ t ∈ Icc a b, ∀ x, |w t x| ≤ B) (x : V) :
    w b x = ∫ y, heatKernel (b - a) (x - y) * w a y := by
  let : NeZero (Module.finrank ℝ V) := ⟨Module.finrank_pos.ne'⟩
  let f : BoundedContinuousFunction V ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (w a)
      (hsp a ⟨le_rfl, hab.le⟩).continuous B
      (fun y => by simpa only [Real.norm_eq_abs] using hB a ⟨le_rfl, hab.le⟩ y)
  let D := RealTimeInterval.closed a b hab.le
  let S := SolutionOn.const (euclideanMetric (E := V)) D
  have hS : IsSolutionOn S :=
    isSolutionOn_const_of_ricciTensor_eq_zero euclideanMetric
      DifferentialGeometry.Geometry.euclideanMetric_ricciTensor D
  have hw : IsHeatSolution S.base.metric a b f w := by
    refine ⟨hc, fun t ht => (hsp t ⟨ht.1.le, ht.2.le⟩).contMDiff, ?_, fun _ => rfl⟩
    intro t ht y
    simpa only [S, SolutionOn.const_metric, sliceLaplacian,
      laplacian_euclideanMetric_of_contDiff_two (hsp t ⟨ht.1.le, ht.2.le⟩)] using!
      heq t ht y
  have hf : IsHeatSolution S.base.metric a b f
      (fun t y => heatScaled (t - a) f y) := by
    simpa only [S, SolutionOn.const] using! isHeatSolution_heatScaled a b f
  have hident := heatSolution_eq_of_bounded_sub_of_complete S hS hab.le
    (show Icc a b ⊆ D.carrier from fun _ h => h)
    (show Ioo a b ⊆ D.regular from fun _ h => h)
    (fun _ _ => euclideanMetric_complete) hw hf
    ⟨B + ‖f‖, fun t ht y => (abs_sub _ _).trans
      (add_le_add (hB t ht y)
        (by simpa only [← Real.norm_eq_abs] using heatScaled_norm (t - a) f y))⟩
  rw [hident b ⟨hab.le, le_rfl⟩ x, ← heatSup_scaled (sub_pos.mpr hab)]
  unfold heatSup supKernel
  have hchange := integral_sub_left_eq_self
    (fun y : V => heatKernel (b - a) y * w a (x - y)) volume x
  simpa only [sub_sub_cancel, smul_eq_mul, f,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hchange.symm

/-- A classical nonnegative Euclidean heat density with mass one and the
actual Dirac probability trace is the standard heat Gaussian. Boundedness is
required only on closed positive-time slabs, not uniformly at time zero.
The trace is taken by the canonical probabilities `w(t) * volume`, on the
right-hand filter inside the same finite time interval. -/
theorem eq_heatKernel_of_probability_trace {T : ℝ} (hT : 0 < T)
    {w : ℝ → V → ℝ} (p : V)
    (hc : ContinuousOn (Function.uncurry w) (Ioo 0 T ×ˢ univ))
    (hsp : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (w t))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x,
      HasDerivAt (fun r => w r x) (Laplacian.laplacian (w t) x) t)
    (hnonneg : ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ w t x)
    (hmass : ∀ t ∈ Ioo 0 T, (∫⁻ x, ENNReal.ofReal (w t x)) = 1)
    (hbound : ∀ a b : ℝ, 0 < a → a ≤ b → b < T →
      ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, |w t x| ≤ B) :
    let μ : Ioo (0 : ℝ) T → ProbabilityMeasure V := fun t =>
      ⟨volume.withDensity (fun x => ENNReal.ofReal (w t x)), ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact hmass t t.property⟩⟩
    Tendsto μ (Filter.comap (Subtype.val : Ioo (0 : ℝ) T → ℝ) (𝓝[>] 0))
      (𝓝 (diracProba p)) → ∀ t ∈ Ioo 0 T, ∀ x, w t x = heatKernel t (x - p) := by
  dsimp only
  intro htrace t ht x
  let μ : Ioo (0 : ℝ) T → ProbabilityMeasure V := fun a =>
    ⟨volume.withDensity (fun y => ENNReal.ofReal (w a y)), ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hmass a a.property⟩⟩
  let l : Filter (Ioo (0 : ℝ) T) := Filter.comap Subtype.val (𝓝[>] 0)
  have hrange : Set.range (Subtype.val : Ioo (0 : ℝ) T → ℝ) ∈ 𝓝[>] (0 : ℝ) := by
    rw [Subtype.range_coe]
    exact inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds hT))
  let : l.NeBot := Filter.NeBot.comap_of_range_mem inferInstance hrange
  have ha0 : Tendsto (fun a : Ioo (0 : ℝ) T => (a : ℝ)) l (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hearly : ∀ᶠ a : Ioo (0 : ℝ) T in l, (a : ℝ) < t / 2 :=
    (tendsto_order.mp ha0).2 _ (half_pos ht.1)
  let F : Ioo (0 : ℝ) T → V → ℝ := fun a y => heatKernel (t - a) (x - y)
  have hmeas (a : Ioo (0 : ℝ) T) : AEStronglyMeasurable (F a) (μ a : Measure V) := by
    apply Continuous.aestronglyMeasurable
    have h := (heatKernel_hasFDeriv (V := V) (t := t - a))
    exact (continuous_iff_continuousAt.mpr fun y => (h y).continuousAt).comp
      (continuous_const.sub continuous_id)
  have hB : ∀ᶠ a in l, ∀ y, ‖F a y‖ ≤
      ((heatScale (t / 2)) ^ Module.finrank ℝ V)⁻¹ * (baseHeatMass V)⁻¹ := by
    filter_upwards [hearly] with a ha y
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (heatKernel_nonneg (by linarith [ht.1]) _)]
    exact heatKernel_half ht.1 ha.le _
  have hjoint : Tendsto (fun q : Ioo (0 : ℝ) T × V => F q.1 q.2)
      (l ×ˢ 𝓝 p) (𝓝 (heatKernel t (x - p))) := by
    have hargs : Tendsto
        (fun q : Ioo (0 : ℝ) T × V => (t - (q.1 : ℝ), x - q.2))
        (l ×ˢ 𝓝 p) (𝓝 (t, x - p)) := by
      simpa only [sub_zero, Function.comp_def] using
        (tendsto_const_nhds.sub (ha0.comp tendsto_fst)).prodMk_nhds
          (tendsto_const_nhds.sub tendsto_snd)
    have hcont : ContinuousAt (fun q : ℝ × V => heatKernel q.1 q.2) (t, x - p) :=
      heatKernel_contDiffOn.continuousOn.continuousAt
        (isOpen_lt continuous_const continuous_fst |>.mem_nhds ht.1)
    exact hcont.tendsto.comp hargs
  have hlimit : Tendsto (fun a => ∫ y, F a y ∂(μ a : Measure V)) l
      (𝓝 (heatKernel t (x - p))) :=
    ProbabilityMeasure.tendsto_integral_of_tendsto_dirac htrace hmeas hB hjoint
  have hrep : (fun a => ∫ y, F a y ∂(μ a : Measure V)) =ᶠ[l] fun _ => w t x := by
    filter_upwards [hearly] with a ha
    have hat : (a : ℝ) < t := by linarith [ht.1]
    obtain ⟨B, hB⟩ := hbound a t a.property.1 hat.le ht.2
    have hs : Icc (a : ℝ) t ⊆ Ioo 0 T := fun q hq =>
      ⟨a.property.1.trans_le hq.1, hq.2.trans_lt ht.2⟩
    have hre := eq_heatSup_of_bounded_classical hat
      (hc.mono (Set.prod_mono hs (Subset.refl _)))
      (fun q hq => hsp q (hs hq))
      (fun q hq => heq q (hs ⟨hq.1.le, hq.2.le⟩)) hB x
    change (∫ y, F a y ∂volume.withDensity (fun y => ENNReal.ofReal (w a y))) = _
    rw [integral_withDensity_ofReal (hsp a a.property).continuous.aemeasurable
      (Eventually.of_forall (hnonneg a a.property))]
    simpa only [F, mul_comm] using hre.symm
  exact tendsto_nhds_unique tendsto_const_nhds (hlimit.congr' hrep)

/-- A genuine second-moment budget of order `t` supplies the Dirac trace in
the Gaussian classifier. The moment is extended nonnegative integration
against the actual density measure, so finiteness is never totalized away. -/
theorem eq_heatKernel_of_secondMoment {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    {w : ℝ → V → ℝ} (p : V)
    (hc : ContinuousOn (Function.uncurry w) (Ioo 0 T ×ˢ univ))
    (hsp : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (w t))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x,
      HasDerivAt (fun r => w r x) (Laplacian.laplacian (w t) x) t)
    (hnonneg : ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ w t x)
    (hmass : ∀ t ∈ Ioo 0 T, (∫⁻ x, ENNReal.ofReal (w t x)) = 1)
    (hbound : ∀ a b : ℝ, 0 < a → a ≤ b → b < T →
      ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, |w t x| ≤ B)
    (hmoment : ∀ t ∈ Ioo 0 T,
      (∫⁻ y, ENNReal.ofReal (dist y p ^ 2)
        ∂volume.withDensity (fun y => ENNReal.ofReal (w t y))) ≤ ENNReal.ofReal (C * t)) :
    ∀ t ∈ Ioo 0 T, ∀ x, w t x = heatKernel t (x - p) := by
  apply eq_heatKernel_of_probability_trace hT p hc hsp heq hnonneg hmass hbound
  let μ : Ioo (0 : ℝ) T → ProbabilityMeasure V := fun a =>
    ⟨volume.withDensity (fun y => ENNReal.ofReal (w a y)), ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hmass a a.property⟩⟩
  let l : Filter (Ioo (0 : ℝ) T) := Filter.comap Subtype.val (𝓝[>] 0)
  change Tendsto μ l (𝓝 (diracProba p))
  have ha0 : Tendsto (fun a : Ioo (0 : ℝ) T => (a : ℝ)) l (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hupper : Tendsto (fun a : Ioo (0 : ℝ) T => ENNReal.ofReal (C * a))
      l (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
      ((ENNReal.continuous_ofReal.tendsto 0).comp ha0) (Or.inr ENNReal.ofReal_ne_top)
    simpa only [ENNReal.ofReal_zero, mul_zero, Function.comp_def,
      ← ENNReal.ofReal_mul hC] using h
  have hv : Tendsto (fun a => metricVariance (μ a : Measure V) (diracProba p : Measure V))
      l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ => bot_le)
    intro a
    simpa only [μ, diracProba, ProbabilityMeasure.coe_mk, metricVariance_dirac_right,
      edist_dist, ← ENNReal.ofReal_pow dist_nonneg] using! hmoment a a.property
  have hroot : Tendsto (fun a =>
      metricVariance (μ a : Measure V) (diracProba p : Measure V) ^ (1 / 2 : ℝ))
      l (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      hv.ennrpow_const (1 / 2 : ℝ)
  apply ProbabilityMeasure.tendsto_of_wassersteinOne_tendsto_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hroot
    (fun _ => bot_le)
    (fun a => ProbabilityMeasure.wassersteinOne_le_rpow_half_metricVariance (μ a) (diracProba p))

end DifferentialGeometry.Analysis.Parabolic.Euclidean

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelTopology
import RicciFlow.Bamler.MetricFlow.RestrictionTopology
import RicciFlow.Bamler.MetricFlow.ForwardHeat
import RicciFlow.Bamler.MetricFlow.Support
import RicciFlow.MeasureTheory.Function.BoundedMeasurableVersion
/-! # Space-time continuity of bounded heat flows
Journal Proposition 3.34(f). Initial functions need only the source's
rowwise integrability; mutual absolute continuity supplies a common
bounded measurable representative before Gaussian regularization.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- Positive-time evolution of bounded rowwise-integrable data is continuous. -/
theorem continuous_heat_of_bounded_integrable (F : MetricFlow.{u} I)
    (s t : I) (hst : s < t) (v : F.Slice s → ℝ)
    (hi : ∀ x, Integrable v (F.kernel s t hst.le x))
    (C : ℝ) (hb : ∀ y, ‖v y‖ ≤ C) :
    Continuous (fun x => ∫ y, v y ∂F.kernel s t hst.le x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hb' : ∀ y, ‖v y‖ ≤ |C| := fun y => (hb y).trans (le_abs_self C)
  obtain ⟨g, hg, hgb, hvg⟩ := exists_bounded_measurable_ae_eq
    (F.kernel s t hst.le x) v (hi x).aestronglyMeasurable |C| (abs_nonneg C) hb'
  have heq : (fun z => ∫ y, v y ∂F.kernel s t hst.le z) =
      (fun z => ∫ y, g y ∂F.kernel s t hst.le z) := by
    funext z
    exact integral_congr_ae ((F.kernel_absolutelyContinuous s t hst z x).ae_eq hvg)
  rw [heq]
  exact (F.continuous_heat_of_bounded s t hst g hg |C| hgb).continuousAt

/-- A bounded earlier heat slice gives continuity of every strictly later slice. -/
theorem HeatFlow.continuous_value_of_bounded_past (F : MetricFlow.{u} I)
    (v : F.HeatFlow) (s t : I) (hst : s < t)
    (C : ℝ) (hb : ∀ y, ‖v.value s y‖ ≤ C) : Continuous (v.value t) := by
  have heq : v.value t = fun x => ∫ y, v.value s y ∂F.kernel s t hst.le x :=
    funext (v.reproduction s t hst.le)
  rw [heq]
  exact F.continuous_heat_of_bounded_integrable s t hst (v.value s)
    (v.integrable s t hst.le) C hb

/-- A bounded continuous heat slice gives natural continuity on its strict future slab. -/
theorem HeatFlow.continuousOn_strictFuture_of_bounded_continuous
    (F : MetricFlow.{u} I) (v : F.HeatFlow) (s : I)
    (hv : Continuous (v.value s)) (C : ℝ) (hb : ∀ y, ‖v.value s y‖ ≤ C) :
    ContinuousOn (fun x : F.SpaceTime => v.value x.time x.point) {x | s < x.time} := by
  let g : BoundedContinuousFunction (F.Slice s) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (v.value s) hv C hb
  have hh := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp
    (F.continuous_pastKernelProbability s)
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (fun x : {x : F.SpaceTime // s < x.time} => v.value x.val.time x.val.point) =
      fun x : {x : F.SpaceTime // s < x.time} =>
        ∫ y, g y ∂(F.kernelProbability s x.val.time x.property.le x.val.point :
          Measure (F.Slice s)) := by
    funext x
    exact v.reproduction s x.val.time x.property.le x.val.point
  change Continuous (fun x : {x : F.SpaceTime // s < x.time} => v.value x.val.time x.val.point)
  rw [heq]
  exact hh

/-- Two earlier times and a bound at the first give space-time continuity at a point. -/
theorem HeatFlow.continuousAt_of_bounded_past (F : MetricFlow.{u} I)
    (v : F.HeatFlow) (x : F.SpaceTime) (q s : I) (hqs : q < s) (hst : s < x.time)
    (C : ℝ) (hb : ∀ y, ‖v.value q y‖ ≤ C) :
    ContinuousAt (fun y : F.SpaceTime => v.value y.time y.point) x := by
  have hcont := v.continuous_value_of_bounded_past F q s hqs C hb
  have hbs : ∀ y, ‖v.value s y‖ ≤ C := by
    intro y
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨v.ge_of_ge F q s hqs.le ?_ y, v.le_of_le F q s hqs.le ?_ y⟩
    · intro z
      exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hb z)).1
    · intro z
      exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hb z)).2
  have hU : IsOpen {y : F.SpaceTime | s < y.time} :=
    isOpen_Ioi.preimage F.continuous_time
  exact (v.continuousOn_strictFuture_of_bounded_continuous F s hcont C hbs).continuousAt
    (hU.mem_nhds hst)


/-- Uniformly bounded heat flows are continuous in their own natural topology. -/
theorem HeatFlow.continuous_of_bounded (F : MetricFlow.{u} I) (v : F.HeatFlow)
    (C : ℝ) (hb : ∀ t (y : F.Slice t), ‖v.value t y‖ ≤ C) :
    Continuous (fun x : F.SpaceTime => v.value x.time x.point) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : IsLeftAccumulationTime I x.time
  · obtain ⟨q, hq, _, hqxt⟩ := hx 1 (by norm_num)
    obtain ⟨s, hs, hqs, hst⟩ := hx ((x.time : ℝ) - q) (sub_pos.mpr hqxt)
    have hqs' : q < s := by linarith
    exact v.continuousAt_of_bounded_past F x ⟨q, hq⟩ ⟨s, hs⟩ hqs' hst C (hb ⟨q, hq⟩)
  · have hn := (isOpen_singleton_iff_nhds_eq_pure x).mp
      (F.isOpen_singleton_of_not_leftAccumulation x hx)
    rw [ContinuousAt, hn]
    exact tendsto_pure_nhds _ _

/-- A bounded heat flow is continuous in the ambient slab topology under left accumulation. -/
theorem HeatFlow.continuous_restricted_of_bounded (F : MetricFlow.{u} I)
    {J : Set ℝ} (hJI : J ⊆ I) (hJ : ∀ t : J, IsLeftAccumulationTime J t)
    (v : (F.restrict hJI).HeatFlow)
    (C : ℝ) (hb : ∀ t (y : (F.restrict hJI).Slice t), ‖v.value t y‖ ≤ C) :
    Continuous (fun x : {x : F.SpaceTime // (x.time : ℝ) ∈ J} =>
      v.value ⟨x.val.time, x.property⟩ x.val.point) :=
  (v.continuous_of_bounded (F.restrict hJI) C hb).comp
    (F.continuous_restrictSpaceTimeEquiv_symm hJI hJ)

/-- A bounded heat flow on a left-open interval is continuous in ambient space-time. -/
theorem HeatFlow.continuous_restricted_of_bounded_interval (F : MetricFlow.{u} I)
    {J : Set ℝ} (hJI : J ⊆ I) (hJ : J.OrdConnected) [NoMinOrder J]
    (v : (F.restrict hJI).HeatFlow)
    (C : ℝ) (hb : ∀ t (y : (F.restrict hJI).Slice t), ‖v.value t y‖ ≤ C) :
    Continuous (fun x : {x : F.SpaceTime // (x.time : ℝ) ∈ J} =>
      v.value ⟨x.val.time, x.property⟩ x.val.point) :=
  v.continuous_restricted_of_bounded F hJI
    (fun t => isLeftAccumulationTime_of_ordConnected hJ t (exists_lt t)) C hb

end Bamler.MetricFlow

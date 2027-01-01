/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.NaturalConvergence
import RicciFlow.Bamler.MetricFlow.Centers
/-! # Convergence of H-centers
Journal Proposition 3.34(g) follows from the actual center transport estimate
and the natural convergence criterion. Existence is supplied by H-concentration;
the convergence statements need only the displayed center inequalities.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- The transport error of H-centers tends to zero as their times approach the terminal time. -/
theorem tendsto_dirac_kernel_of_isHCenter (F : MetricFlow.{u} I) {α : Type*}
    (f : α → F.SpaceTime) (l : Filter α) (x : F.SpaceTime) (H : ℝ≥0)
    (hbefore : ∀ i, (f i).time ≤ x.time)
    (ht : Tendsto (fun i => (f i).time.val) l (𝓝 (x.time : ℝ)))
    (hc : ∀ i, F.IsHCenter H (f i).time x.time (hbefore i) x.point (f i).point) :
    Tendsto (fun i => wassersteinOnePrimal (Measure.dirac (f i).point).toProbabilityMeasure
      (F.kernelProbability (f i).time x.time (hbefore i) x.point)) l (𝓝 0) := by
  have hbound : Tendsto (fun i =>
      ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((x.time : ℝ) - (f i).time)))) l (𝓝 0) := by
    have hdt : Tendsto (fun i => (x.time : ℝ) - (f i).time) l
        (𝓝 ((x.time : ℝ) - x.time)) := tendsto_const_nhds.sub ht
    have hz := ENNReal.tendsto_ofReal (hdt.const_mul (H : ℝ)).sqrt
    simpa using hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ => bot_le) (fun i => F.wassersteinOnePrimal_le_of_isHCenter _ _ _ (hc i))

/-- H-centers converge naturally as their earlier times approach the terminal time. -/
theorem tendsto_of_isHCenter (F : MetricFlow.{u} I) {α : Type*}
    (f : α → F.SpaceTime) (l : Filter α) (x : F.SpaceTime) (H : ℝ≥0)
    (hbefore : ∀ i, (f i).time ≤ x.time)
    (ht : Tendsto (fun i => (f i).time.val) l (𝓝 (x.time : ℝ)))
    (hc : ∀ i, F.IsHCenter H (f i).time x.time (hbefore i) x.point (f i).point) :
    Tendsto f l (𝓝 x) := by
  by_cases hx : IsLeftAccumulationTime I x.time
  · exact F.tendsto_of_time_of_hasPastKernelLimit f l x hx ht
      (F.hasPastKernelLimit_of_dirac_kernel_tendsto f l x hbefore ht
        (F.tendsto_dirac_kernel_of_isHCenter f l x H hbefore ht hc))
  · have heq_center (y : F.SpaceTime) (h : y.time ≤ x.time) (he : y.time = x.time)
        (hy : F.IsHCenter H y.time x.time h x.point y.point) : y = x := by
      rcases x with ⟨t, w⟩
      rcases y with ⟨s, z⟩
      change s = t at he
      subst s
      have hzw : z = w := (F.isHCenter_same_time_iff H t w z).mp hy
      subst z
      rfl
    have heq : f =ᶠ[l] fun _ => x := by
      filter_upwards [F.eventually_time_eq_of_tendsto_below f l x hx hbefore ht] with i hi
      exact heq_center (f i) (hbefore i) hi (hc i)
    exact tendsto_const_nhds.congr' heq.symm

end Bamler.MetricFlow

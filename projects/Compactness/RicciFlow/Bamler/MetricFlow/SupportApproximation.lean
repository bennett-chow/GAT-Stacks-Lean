/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Filter.ApproximateSelection
import RicciFlow.Bamler.MetricFlow.CenterConvergence
import RicciFlow.Bamler.MetricFlow.Support
import RicciFlow.MeasureTheory.MetricVariance.MassBallRadius
import Mathlib.MeasureTheory.Integral.Average
/-! # Forward approximation of support points
The construction uses an actual conjugate heat flow, or an actual future point
whose backward kernels supply that flow. These witnesses make nonemptiness
explicit in the source proof of journal Proposition 3.34(h).
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- A mixture's positive ball mass and small concentration error give a nearby backward kernel. -/
theorem exists_kernel_close_of_mixture (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t)
    (ν : ProbabilityMeasure (F.Slice t)) (x : F.Slice s) (r : ℝ) (hr : 0 < r)
    (hsmall : ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) <
      (F.kernel s t hst ∘ₘ (ν : Measure (F.Slice t))) (Metric.closedBall x (r / 4)) *
        ENNReal.ofReal (r / 4) ^ 2)
    (hroot : Real.sqrt ((H : ℝ) * ((t : ℝ) - s)) < r / 2) :
    ∃ y : F.Slice t, wassersteinOnePrimal (F.kernelProbability s t hst y)
      (Measure.dirac x).toProbabilityMeasure < ENNReal.ofReal r := by
  let A : Set (F.Slice s) := Metric.closedBall x (r / 4)
  have hA : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have heval : (∫⁻ y, F.kernel s t hst y A ∂(ν : Measure (F.Slice t))) =
      (F.kernel s t hst ∘ₘ (ν : Measure (F.Slice t))) A := by
    rw [Measure.bind_apply hA (by fun_prop)]
  obtain ⟨y, hy⟩ := exists_lintegral_le (μ := (ν : Measure (F.Slice t)))
    (f := fun y => F.kernel s t hst y A) (by rw [heval]; finiteness)
  rw [heval] at hy
  obtain ⟨z, hz⟩ := F.exists_isHCenter hF s t hst y
  have hdist : dist z x ≤ r / 4 + r / 4 :=
    dist_le_add_of_metricVariance_and_mass (F.kernel s t hst y)
      (by positivity) hz hsmall hy
  refine ⟨y, ?_⟩
  calc
    wassersteinOnePrimal (F.kernelProbability s t hst y) (Measure.dirac x).toProbabilityMeasure
      ≤ wassersteinOnePrimal (F.kernelProbability s t hst y)
          (Measure.dirac z).toProbabilityMeasure +
        wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
          (Measure.dirac x).toProbabilityMeasure :=
      wassersteinOnePrimal_triangle _ _ _
    _ ≤ ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t : ℝ) - s))) + edist z x := by
      rw [wassersteinOnePrimal_comm (F.kernelProbability s t hst y),
        wassersteinOnePrimal_eq_wassersteinOne (Measure.dirac z).toProbabilityMeasure
          (Measure.dirac x).toProbabilityMeasure, wassersteinOne_dirac_dirac]
      exact add_le_add (F.wassersteinOnePrimal_le_of_isHCenter s t hst hz) le_rfl
    _ < ENNReal.ofReal r := by
      rw [edist_dist, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) dist_nonneg]
      apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (add_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mpr
      linarith

/-- A support point has arbitrarily close backward kernels at sufficiently nearby later times. -/
theorem ConjugateHeatFlow.eventually_exists_kernel_close_of_mem_support (F : MetricFlow.{u} I)
    {H : ℝ≥0} (hF : F.IsHConcentrated H) {α : Type*}
    (μ : F.ConjugateHeatFlow) (t : α → I) (l : Filter α) (s : I)
    (hbefore : ∀ i, s ≤ t i)
    (ht : Tendsto (fun i => (t i : ℝ)) l (𝓝 (s : ℝ)))
    (x : F.Slice s) (hx : x ∈ (μ.probability s : Measure (F.Slice s)).support)
    (r : ℝ) (hr : 0 < r) :
    ∀ᶠ i in l, ∃ y : F.Slice (t i),
      wassersteinOnePrimal (F.kernelProbability s (t i) (hbefore i) y)
        (Measure.dirac x).toProbabilityMeasure < ENNReal.ofReal r := by
  let c := (μ.probability s : Measure (F.Slice s)) (Metric.closedBall x (r / 4))
  have hc : 0 < c := (Measure.mem_support_iff_forall x).mp hx _
    (Metric.closedBall_mem_nhds x (by positivity))
  have hdt : Tendsto (fun i => ((t i : ℝ) - s)) l (𝓝 ((s : ℝ) - s)) :=
    ht.sub tendsto_const_nhds
  have hv : Tendsto (fun i => ENNReal.ofReal ((H : ℝ) * ((t i : ℝ) - s))) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hdt.const_mul (H : ℝ))
  have hrho : Tendsto (fun i => Real.sqrt ((H : ℝ) * ((t i : ℝ) - s))) l (𝓝 0) := by
    simpa using (hdt.const_mul (H : ℝ)).sqrt
  have hsmall : ∀ᶠ i in l, ENNReal.ofReal ((H : ℝ) * ((t i : ℝ) - s)) <
      c * ENNReal.ofReal (r / 4) ^ 2 :=
    hv.eventually_lt_const (by positivity)
  have hroot : ∀ᶠ i in l, Real.sqrt ((H : ℝ) * ((t i : ℝ) - s)) < r / 2 :=
    hrho.eventually_lt_const (by positivity)
  filter_upwards [hsmall, hroot] with i hi hri
  apply F.exists_kernel_close_of_mixture hF s (t i) (hbefore i) (μ.probability (t i)) x r hr _ hri
  simpa only [← μ.reproduction s (t i) (hbefore i)] using hi

/-- H-concentrated backward kernels have finite transport distance from every earlier point mass. -/
theorem wassersteinOnePrimal_kernel_dirac_ne_top (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t) (y : F.Slice t) (x : F.Slice s) :
    wassersteinOnePrimal (F.kernelProbability s t hst y)
      (Measure.dirac x).toProbabilityMeasure ≠ ∞ := by
  obtain ⟨z, hz⟩ := F.exists_isHCenter hF s t hst y
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t : ℝ) - s))) +
    edist z x) (by finiteness)
  calc
    _ ≤ wassersteinOnePrimal (F.kernelProbability s t hst y)
          (Measure.dirac z).toProbabilityMeasure +
        wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
          (Measure.dirac x).toProbabilityMeasure :=
      wassersteinOnePrimal_triangle _ _ _
    _ ≤ _ := by
      rw [wassersteinOnePrimal_comm (F.kernelProbability s t hst y),
        wassersteinOnePrimal_eq_wassersteinOne (Measure.dirac z).toProbabilityMeasure
          (Measure.dirac x).toProbabilityMeasure, wassersteinOne_dirac_dirac]
      exact add_le_add (F.wassersteinOnePrimal_le_of_isHCenter s t hst hz) le_rfl


/-- Choose actual later points whose backward kernels converge to a supported point mass. -/
theorem ConjugateHeatFlow.exists_tendsto_kernel_dirac_of_mem_support
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (t : ℕ → I) (s : I) (hbefore : ∀ n, s ≤ t n)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ)))
    (x : F.Slice s) (hx : x ∈ (μ.probability s : Measure (F.Slice s)).support) :
    ∃ y : ∀ n, F.Slice (t n),
      Tendsto (fun n => wassersteinOnePrimal (F.kernelProbability s (t n) (hbefore n) (y n))
        (Measure.dirac x).toProbabilityMeasure) atTop (𝓝 0) := by
  refine ENNReal.exists_tendsto_zero_of_eventually_exists
    (fun n (y : F.Slice (t n)) => wassersteinOnePrimal
      (F.kernelProbability s (t n) (hbefore n) y) (Measure.dirac x).toProbabilityMeasure) ?_ ?_
  · intro n
    obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure (μ.probability (t n) : Measure (F.Slice (t n)))
    exact ⟨y, F.wassersteinOnePrimal_kernel_dirac_ne_top hF s (t n) (hbefore n) y x⟩
  · intro r hr
    exact μ.eventually_exists_kernel_close_of_mem_support F hF t atTop s hbefore ht x hx r hr

/-- A future-kernel Dirac limit controls every strict-past kernel limit. -/
theorem hasPastKernelLimit_of_kernel_dirac_tendsto (F : MetricFlow.{u} I) {α : Type*}
    (f : α → F.SpaceTime) (l : Filter α) (x : F.SpaceTime)
    (hafter : ∀ i, x.time ≤ (f i).time)
    (hd : Tendsto (fun i => wassersteinOnePrimal
      (F.kernelProbability x.time (f i).time (hafter i) (f i).point)
      (Measure.dirac x.point).toProbabilityMeasure) l (𝓝 0)) :
    F.HasPastKernelLimit f l x := by
  intro s hs ε hε
  have hcost := hd.eventually_lt_const (show (0 : ℝ≥0∞) < ε by exact_mod_cast hε)
  filter_upwards [hcost] with i hi
  refine ⟨hs.le.trans (hafter i), ?_⟩
  have hcon := F.wassersteinOnePrimal_kernel_mono_of_terminal_times
    s x.time (f i).time x.time hs.le (hafter i) le_rfl (f i).point x.point
  rw [F.kernelProbability_self] at hcon
  exact hcon.trans_lt hi

/-- The chosen forward approximations also converge naturally at a left-accumulation time. -/
theorem ConjugateHeatFlow.exists_tendsto_spaceTime_of_mem_support
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (t : ℕ → I) (s : I) (hbefore : ∀ n, s ≤ t n)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ)))
    (hs : IsLeftAccumulationTime I s)
    (x : F.Slice s) (hx : x ∈ (μ.probability s : Measure (F.Slice s)).support) :
    ∃ y : ∀ n, F.Slice (t n),
      Tendsto (fun n => wassersteinOnePrimal (F.kernelProbability s (t n) (hbefore n) (y n))
        (Measure.dirac x).toProbabilityMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => (⟨t n, y n⟩ : F.SpaceTime)) atTop (𝓝 (⟨s, x⟩ : F.SpaceTime)) := by
  obtain ⟨y, hy⟩ := μ.exists_tendsto_kernel_dirac_of_mem_support F hF t s hbefore ht x hx
  refine ⟨y, hy, ?_⟩
  exact F.tendsto_of_time_of_hasPastKernelLimit _ atTop ⟨s, x⟩ hs ht
    (F.hasPastKernelLimit_of_kernel_dirac_tendsto _ atTop ⟨s, x⟩ hbefore hy)

/-- An actual future terminal point supplies forward approximation of intrinsic support points. -/
theorem exists_tendsto_kernel_dirac_of_sliceSupport_of_terminal (F : MetricFlow.{u} I)
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (t : ℕ → I) (s T : I) (hsT : s < T)
    (hbefore : ∀ n, s ≤ t n) (hafter : ∀ n, t n ≤ T)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ)))
    (w : F.Slice T) (x : F.Slice s) (hx : x ∈ F.sliceSupport s) :
    ∃ y : ∀ n, F.Slice (t n),
      Tendsto (fun n => wassersteinOnePrimal (F.kernelProbability s (t n) (hbefore n) (y n))
        (Measure.dirac x).toProbabilityMeasure) atTop (𝓝 0) := by
  let hJI : I ∩ Iic (T : ℝ) ⊆ I := inter_subset_left
  let F' := F.restrict hJI
  let μ := F.conjugateHeatKernel T w
  let s' : ↥(I ∩ Iic (T : ℝ)) := ⟨s, s.property, hsT.le⟩
  let t' (n : ℕ) : ↥(I ∩ Iic (T : ℝ)) := ⟨t n, (t n).property, hafter n⟩
  have hx' : x ∈ (μ.probability s' : Measure (F'.Slice s')).support := by
    change x ∈ (F.kernel s T hsT.le w).support
    rw [← F.sliceSupport_eq_kernel_support s T hsT w]
    exact hx
  obtain ⟨y, hy⟩ := μ.exists_tendsto_kernel_dirac_of_mem_support
    F' (hF.restrict F hJI) t' s' hbefore ht x hx'
  exact ⟨y, hy⟩

/-- With left accumulation, terminal-point-supported approximations also converge in space-time. -/
theorem exists_tendsto_spaceTime_of_sliceSupport_of_terminal (F : MetricFlow.{u} I)
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (t : ℕ → I) (s T : I) (hsT : s < T)
    (hbefore : ∀ n, s ≤ t n) (hafter : ∀ n, t n ≤ T)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ)))
    (hs : IsLeftAccumulationTime I s)
    (w : F.Slice T) (x : F.Slice s) (hx : x ∈ F.sliceSupport s) :
    ∃ y : ∀ n, F.Slice (t n),
      Tendsto (fun n => wassersteinOnePrimal (F.kernelProbability s (t n) (hbefore n) (y n))
        (Measure.dirac x).toProbabilityMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => (⟨t n, y n⟩ : F.SpaceTime)) atTop (𝓝 (⟨s, x⟩ : F.SpaceTime)) := by
  obtain ⟨y, hy⟩ := F.exists_tendsto_kernel_dirac_of_sliceSupport_of_terminal
    hF t s T hsT hbefore hafter ht w x hx
  refine ⟨y, hy, ?_⟩
  exact F.tendsto_of_time_of_hasPastKernelLimit _ atTop ⟨s, x⟩ hs ht
    (F.hasPastKernelLimit_of_kernel_dirac_tendsto _ atTop ⟨s, x⟩ hbefore hy)

/-- Decreasing future times need only one actual point at their first time. -/
theorem exists_tendsto_kernel_dirac_of_sliceSupport_of_antitone
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (t : ℕ → I) (s : I) (hmono : Antitone t) (hbefore : ∀ n, s ≤ t n)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ)))
    (w : F.Slice (t 0)) (x : F.Slice s) (hx : x ∈ F.sliceSupport s) :
    ∃ y : ∀ n, F.Slice (t n),
      Tendsto (fun n => wassersteinOnePrimal (F.kernelProbability s (t n) (hbefore n) (y n))
        (Measure.dirac x).toProbabilityMeasure) atTop (𝓝 0) := by
  by_cases heq : s = t 0
  · have htime (n : ℕ) : t n = s := le_antisymm
      (by simpa only [← heq] using hmono (Nat.zero_le n)) (hbefore n)
    have hex (n : ℕ) : ∃ y : F.Slice (t n),
        wassersteinOnePrimal (F.kernelProbability s (t n) (hbefore n) y)
          (Measure.dirac x).toProbabilityMeasure = 0 := by
      rcases htime n with heq'
      cases heq'
      exact ⟨x, by rw [F.kernelProbability_self, wassersteinOnePrimal_self]⟩
    choose y hy using hex
    exact ⟨y, by simpa only [hy] using (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))⟩
  · exact F.exists_tendsto_kernel_dirac_of_sliceSupport_of_terminal hF t s (t 0)
      (lt_of_le_of_ne (hbefore 0) heq) hbefore (fun n => hmono (Nat.zero_le n)) ht w x hx
/-- The source's decreasing-time approximation also converges naturally at left accumulation. -/
theorem exists_tendsto_spaceTime_of_sliceSupport_of_antitone
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (t : ℕ → I) (s : I) (hmono : Antitone t) (hbefore : ∀ n, s ≤ t n)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ)))
    (hs : IsLeftAccumulationTime I s)
    (w : F.Slice (t 0)) (x : F.Slice s) (hx : x ∈ F.sliceSupport s) :
    ∃ y : ∀ n, F.Slice (t n),
      Tendsto (fun n => wassersteinOnePrimal (F.kernelProbability s (t n) (hbefore n) (y n))
        (Measure.dirac x).toProbabilityMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => (⟨t n, y n⟩ : F.SpaceTime)) atTop (𝓝 (⟨s, x⟩ : F.SpaceTime)) := by
  obtain ⟨y, hy⟩ := F.exists_tendsto_kernel_dirac_of_sliceSupport_of_antitone
    hF t s hmono hbefore ht w x hx
  exact ⟨y, hy, F.tendsto_of_time_of_hasPastKernelLimit _ atTop ⟨s, x⟩ hs ht
    (F.hasPastKernelLimit_of_kernel_dirac_tendsto _ atTop ⟨s, x⟩ hbefore hy)⟩

end Bamler.MetricFlow

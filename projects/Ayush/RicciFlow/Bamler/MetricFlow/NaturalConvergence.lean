/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicTopology
/-! # Natural convergence and strict-past kernel limits
Journal Proposition 3.34(c), with the corrected left-accumulation hypothesis.
The kernel-limit predicate includes the eventual domain of each partial kernel;
it makes no arbitrary choice of measures outside that domain.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- Convergence of actual backward kernels on every strict-past slice,
with their eventual domains included in the assertion. -/
def HasPastKernelLimit (F : MetricFlow.{u} I) {α : Type*}
    (f : α → F.SpaceTime) (l : Filter α) (x : F.SpaceTime) : Prop :=
  ∀ (s : I) (hs : s < x.time) (ε : ℝ≥0), 0 < ε →
    ∀ᶠ i in l, ∃ hsi : s ≤ (f i).time,
      wassersteinOnePrimal (F.kernelProbability s (f i).time hsi (f i).point)
        (F.kernelProbability s x.time hs.le x.point) < (ε : ℝ≥0∞)

/-- Natural convergence implies convergence of each strict-past kernel. -/
theorem hasPastKernelLimit_of_tendsto (F : MetricFlow.{u} I) {α : Type*}
    (f : α → F.SpaceTime) (l : Filter α) (x : F.SpaceTime)
    (hf : Tendsto f l (𝓝 x)) : F.HasPastKernelLimit f l x := by
  intro s hs ε hε
  have hx : x ∈ F.pastKernelBall s (F.kernelProbability s x.time hs.le x.point) ε := by
    refine ⟨hs, ?_⟩
    rw [wassersteinOnePrimal_self]
    exact_mod_cast hε
  have hmem := (F.isOpen_pastKernelBall s _ ε).mem_nhds hx
  filter_upwards [hf.eventually hmem] with i hi
  obtain ⟨hsi, hcost⟩ := hi
  exact ⟨hsi.le, by rwa [wassersteinOnePrimal_comm]⟩

/-- Time and past-kernel convergence imply natural convergence at left accumulation. -/
theorem tendsto_of_time_of_hasPastKernelLimit (F : MetricFlow.{u} I) {α : Type*}
    (f : α → F.SpaceTime) (l : Filter α) (x : F.SpaceTime)
    (hx : IsLeftAccumulationTime I x.time)
    (ht : Tendsto (fun i => (f i).time.val) l (𝓝 (x.time : ℝ)))
    (hk : F.HasPastKernelLimit f l x) : Tendsto f l (𝓝 x) := by
  rw [tendsto_def]
  intro U hU
  obtain ⟨r, hr, hb, hsub⟩ := (F.mem_nhds_iff_exists_parabolicBall x hx U).mp hU
  let s : I := ⟨(x.time : ℝ) - (r ^ 2 : ℝ≥0), hb⟩
  have hpos : (0 : ℝ) < (r ^ 2 : ℝ≥0) := by exact_mod_cast pow_pos hr 2
  have hs : s < x.time := by change (x.time : ℝ) - (r ^ 2 : ℝ≥0) < x.time; linarith
  have htime : ∀ᶠ i in l, ((f i).time : ℝ) < (x.time : ℝ) + (r ^ 2 : ℝ≥0) :=
    ht.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [htime, hk s hs r hr] with i hi hki
  obtain ⟨hsi, hcost⟩ := hki
  apply hsub
  exact ⟨hsi, hi.le, by rwa [wassersteinOnePrimal_comm]⟩

/-- The full journal convergence criterion, generalized from sequences to arbitrary filters. -/
theorem tendsto_iff_time_and_pastKernels (F : MetricFlow.{u} I) {α : Type*}
    (f : α → F.SpaceTime) (l : Filter α) (x : F.SpaceTime)
    (hx : IsLeftAccumulationTime I x.time) :
    Tendsto f l (𝓝 x) ↔
      Tendsto (fun i => (f i).time.val) l (𝓝 (x.time : ℝ)) ∧
      F.HasPastKernelLimit f l x := by
  constructor
  · intro hf
    exact ⟨F.continuous_time.continuousAt.tendsto.comp hf,
      F.hasPastKernelLimit_of_tendsto f l x hf⟩
  · rintro ⟨ht, hk⟩
    exact F.tendsto_of_time_of_hasPastKernelLimit f l x hx ht hk

/-- The equal-time transition probability is the actual Dirac probability. -/
theorem kernelProbability_self (F : MetricFlow.{u} I) (t : I) (x : F.Slice t) :
    F.kernelProbability t t le_rfl x = (Measure.dirac x).toProbabilityMeasure := by
  apply Subtype.ext
  change F.kernel t t le_rfl x = Measure.dirac x
  rw [F.kernel_refl, ProbabilityTheory.Kernel.id_apply]

/-- Vanishing transport error at varying earlier times controls all strict-past kernels. -/
theorem hasPastKernelLimit_of_dirac_kernel_tendsto (F : MetricFlow.{u} I) {α : Type*}
    (f : α → F.SpaceTime) (l : Filter α) (x : F.SpaceTime)
    (hbefore : ∀ i, (f i).time ≤ x.time)
    (ht : Tendsto (fun i => (f i).time.val) l (𝓝 (x.time : ℝ)))
    (hd : Tendsto (fun i => wassersteinOnePrimal (Measure.dirac (f i).point).toProbabilityMeasure
      (F.kernelProbability (f i).time x.time (hbefore i) x.point)) l (𝓝 0)) :
    F.HasPastKernelLimit f l x := by
  intro s hs ε hε
  have htime : ∀ᶠ i in l, (s : ℝ) < (f i).time :=
    ht.eventually (Ioi_mem_nhds hs)
  have hcost : ∀ᶠ i in l, wassersteinOnePrimal (Measure.dirac (f i).point).toProbabilityMeasure
      (F.kernelProbability (f i).time x.time (hbefore i) x.point) < (ε : ℝ≥0∞) :=
    hd.eventually_lt_const (by exact_mod_cast hε)
  filter_upwards [htime, hcost] with i hi hdi
  have hsi : s ≤ (f i).time := hi.le
  refine ⟨hsi, ?_⟩
  have hcon := F.wassersteinOnePrimal_kernel_mono_of_terminal_times
    s (f i).time (f i).time x.time hsi le_rfl (hbefore i) (f i).point x.point
  rw [F.kernelProbability_self] at hcon
  exact hcon.trans_lt hdi

/-- A nontrivial limit of strictly earlier times supplies left accumulation. -/
theorem isLeftAccumulationTime_of_tendsto_below {α : Type*} (l : Filter α) [l.NeBot]
    (g : α → I) (t : ℝ) (hg : ∀ i, (g i : ℝ) < t)
    (ht : Tendsto (fun i => (g i : ℝ)) l (𝓝 t)) :
    IsLeftAccumulationTime I t := by
  intro ε hε
  have hevent : ∀ᶠ i in l, t - ε < (g i : ℝ) :=
    ht.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨i, hi⟩ := hevent.exists
  exact ⟨g i, (g i).property, hi, hg i⟩


/-- At a time isolated from the left, converging earlier times eventually equal the limit. -/
theorem eventually_time_eq_of_tendsto_below (F : MetricFlow.{u} I) {α : Type*}
    (f : α → F.SpaceTime) (l : Filter α) (x : F.SpaceTime)
    (hx : ¬ IsLeftAccumulationTime I x.time)
    (hbefore : ∀ i, (f i).time ≤ x.time)
    (ht : Tendsto (fun i => (f i).time.val) l (𝓝 (x.time : ℝ))) :
    ∀ᶠ i in l, (f i).time = x.time := by
  classical
  unfold IsLeftAccumulationTime at hx
  push Not at hx
  obtain ⟨ε, hε, hgap⟩ := hx
  have hevent : ∀ᶠ i in l, (x.time : ℝ) - ε < (f i).time :=
    ht.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hevent] with i hi
  apply le_antisymm (hbefore i)
  exact hgap (f i).time (f i).time.property hi


end Bamler.MetricFlow

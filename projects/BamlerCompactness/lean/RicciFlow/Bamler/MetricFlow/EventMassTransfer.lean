/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianEvent
import RicciFlow.Bamler.MetricFlow.HeatFlow
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
/-! # Transfer of vanishing event mass before a common terminal time
The Gaussian law supplies a positive lower bound from a single row on a ball of
positive terminal mass. Dominated convergence then transfers vanishing event mass.
This is the future-time mass-transfer step in journal Theorem 4.9(b) to (e).
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- General Gaussian-profile lower bounds propagate between rows of a backward kernel. -/
theorem gaussianProfile_sub_dist_le_kernel_real (F : MetricFlow.{u} I)
    (s t : I) (hst : s < t) {A : Set (F.Slice s)} (hA : MeasurableSet A)
    (x y : F.Slice t) {a : ℝ}
    (hx : gaussianProfile a ≤ (F.kernel s t hst.le x).real A) :
    gaussianProfile (a - dist x y / Real.sqrt ((t : ℝ) - s)) ≤
      (F.kernel s t hst.le y).real A := by
  simpa only [integral_indicator_one hA] using
    F.gaussianProfile_sub_dist_le_integral s t hst
      (measurable_const.indicator hA) (u := A.indicator 1)
      (fun z => by by_cases hz : z ∈ A <;> simp [hz]) x y
      (by simpa only [integral_indicator_one hA] using hx)

/-- A positive event-probability threshold at one terminal point forces a uniform positive
average against any terminal probability, a positive time before that terminal slice. -/
theorem exists_pos_comp_lower_bound_of_kernel_profile
    (F : MetricFlow.{u} I) (t : I) (ν : ProbabilityMeasure (F.Slice t))
    (x : F.Slice t) (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ (s : I) (hst : s < t),
      τ ≤ (t : ℝ) - s → ∀ A : Set (F.Slice s), MeasurableSet A →
      gaussianProfile a ≤ (F.kernel s t hst.le x).real A →
      c ≤ (F.kernel s t hst.le ∘ₘ (ν : Measure (F.Slice t))) A := by
  have hν : (ν : Measure (F.Slice t)) ≠ 0 := by
    intro h
    have hh := congrArg (fun m : Measure (F.Slice t) => m univ) h
    simp at hh
  obtain ⟨R, hR⟩ := exists_pos_ball (μ := (ν : Measure (F.Slice t))) x hν
  let b := ENNReal.ofReal (gaussianProfile (a - (R : ℝ) / Real.sqrt τ))
  refine ⟨b * (ν : Measure (F.Slice t)) (Metric.ball x R),
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (gaussianProfile_mem_Ioo _).1).ne' hR.ne',
    ?_⟩
  intro s hst hgap A hA hx
  rw [Measure.bind_apply hA (F.kernel s t hst.le).aemeasurable]
  calc
    _ = ∫⁻ y in Metric.ball x (R : ℝ), b ∂(ν : Measure (F.Slice t)) :=
      (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in Metric.ball x (R : ℝ), F.kernel s t hst.le y A
        ∂(ν : Measure (F.Slice t)) := by
      apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
      intro y hy
      have hdist : dist x y ≤ (R : ℝ) := by
        rw [dist_comm]
        exact (Metric.mem_ball.mp hy).le
      have hdiv := div_le_div₀ (by positivity : 0 ≤ (R : ℝ)) hdist
        (Real.sqrt_pos.mpr hτ) (Real.sqrt_le_sqrt hgap)
      have hb : gaussianProfile (a - (R : ℝ) / Real.sqrt τ) ≤
          (F.kernel s t hst.le y).real A :=
        (strictMono_gaussianProfile.monotone (sub_le_sub_left hdiv a)).trans
          (F.gaussianProfile_sub_dist_le_kernel_real s t hst hA x y hx)
      exact (ENNReal.ofReal_le_ofReal hb).trans_eq (ofReal_measureReal (measure_ne_top _ _))
    _ ≤ _ := setLIntegral_le_lintegral _ _
/-- Vanishing averaged event mass forces vanishing mass in every row when the backward
time gap stays bounded below by a positive constant. -/
theorem tendsto_kernel_event_zero_of_comp
    (F : MetricFlow.{u} I) (t : I) (ν : ProbabilityMeasure (F.Slice t))
    {ι : Type v} (l : Filter ι) (s : ι → I) (hs : ∀ i, s i < t)
    (A : ∀ i, Set (F.Slice (s i))) (hA : ∀ i, MeasurableSet (A i))
    {τ : ℝ} (hτ : 0 < τ) (hgap : ∀ᶠ i in l, τ ≤ (t : ℝ) - s i)
    (hν : Tendsto (fun i => (F.kernel (s i) t (hs i).le ∘ₘ
      (ν : Measure (F.Slice t))) (A i)) l (𝓝 0)) (x : F.Slice t) :
    Tendsto (fun i => F.kernel (s i) t (hs i).le x (A i)) l (𝓝 0) := by
  apply (ENNReal.tendsto_toReal_zero_iff (fun i => measure_ne_top _ _)).mp
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le ENNReal.toReal_nonneg
  · intro ε hε
    obtain ⟨a, ha⟩ := (tendsto_gaussianProfile_atBot.eventually (gt_mem_nhds hε)).exists
    obtain ⟨c, hc, hlow⟩ := F.exists_pos_comp_lower_bound_of_kernel_profile t ν x a hτ
    filter_upwards [hgap, hν.eventually (gt_mem_nhds hc)] with i hi hsmall
    have hlt : (F.kernel (s i) t (hs i).le x).real (A i) < gaussianProfile a := by
      apply lt_of_not_ge
      intro hlarge
      exact not_le_of_gt hsmall (hlow (s i) (hs i) hi (A i) (hA i) hlarge)
    exact hlt.trans ha

/-- Vanishing event mass transfers between arbitrary terminal probabilities evolved by the
same kernels, uniformly away from the terminal time. -/
theorem tendsto_comp_event_zero_of_comp
    (F : MetricFlow.{u} I) (t : I) (ν μ : ProbabilityMeasure (F.Slice t))
    {ι : Type v} (l : Filter ι) [l.IsCountablyGenerated]
    (s : ι → I) (hs : ∀ i, s i < t)
    (A : ∀ i, Set (F.Slice (s i))) (hA : ∀ i, MeasurableSet (A i))
    {τ : ℝ} (hτ : 0 < τ) (hgap : ∀ᶠ i in l, τ ≤ (t : ℝ) - s i)
    (hν : Tendsto (fun i => (F.kernel (s i) t (hs i).le ∘ₘ
      (ν : Measure (F.Slice t))) (A i)) l (𝓝 0)) :
    Tendsto (fun i => (F.kernel (s i) t (hs i).le ∘ₘ
      (μ : Measure (F.Slice t))) (A i)) l (𝓝 0) := by
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := (μ : Measure (F.Slice t)))
    (F := fun i x => F.kernel (s i) t (hs i).le x (A i)) (f := fun _ => 0) (fun _ => 1)
    (Eventually.of_forall fun i => Kernel.measurable_coe _ (hA i))
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => prob_le_one)
    (by simp)
    (Eventually.of_forall fun x => F.tendsto_kernel_event_zero_of_comp t ν l s hs A hA hτ hgap hν x)
  simp_rw [Measure.bind_apply (hA _) (F.kernel _ _ _).aemeasurable]
  simpa only [lintegral_zero] using h
/-- On times separated from a common future time, vanishing event mass transfers between
conjugate heat flows. No concentration or moment bound is required. -/
theorem ConjugateHeatFlow.tendsto_event_zero_of_other
    (F : MetricFlow.{u} I) (ν μ : F.ConjugateHeatFlow) (t : I)
    {ι : Type v} (l : Filter ι) [l.IsCountablyGenerated]
    (s : ι → I) (hs : ∀ i, s i < t)
    (A : ∀ i, Set (F.Slice (s i))) (hA : ∀ i, MeasurableSet (A i))
    {τ : ℝ} (hτ : 0 < τ) (hgap : ∀ᶠ i in l, τ ≤ (t : ℝ) - s i)
    (hν : Tendsto (fun i => (ν.probability (s i) : Measure (F.Slice (s i))) (A i)) l (𝓝 0)) :
    Tendsto (fun i => (μ.probability (s i) : Measure (F.Slice (s i))) (A i)) l (𝓝 0) := by
  simp_rw [ν.reproduction (s _) t (hs _).le] at hν
  simp_rw [μ.reproduction (s _) t (hs _).le]
  exact F.tendsto_comp_event_zero_of_comp t (ν.probability t) (μ.probability t)
    l s hs A hA hτ hgap hν

/-- A limit strictly before a common terminal time supplies the gap for mass transfer. -/
theorem ConjugateHeatFlow.tendsto_event_zero_of_other_of_time_limit
    (F : MetricFlow.{u} I) (ν μ : F.ConjugateHeatFlow) (t : I)
    {ι : Type v} (l : Filter ι) [l.IsCountablyGenerated]
    (s : ι → I) (hs : ∀ i, s i < t) {s₀ : ℝ} (hs₀ : s₀ < t)
    (hlim : Tendsto (fun i => (s i : ℝ)) l (𝓝 s₀))
    (A : ∀ i, Set (F.Slice (s i))) (hA : ∀ i, MeasurableSet (A i))
    (hν : Tendsto (fun i => (ν.probability (s i) : Measure (F.Slice (s i))) (A i)) l (𝓝 0)) :
    Tendsto (fun i => (μ.probability (s i) : Measure (F.Slice (s i))) (A i)) l (𝓝 0) := by
  apply ν.tendsto_event_zero_of_other F μ t l s hs A hA
    (τ := ((t : ℝ) - s₀) / 2) (by linarith) _ hν
  have h := ((tendsto_const_nhds (x := (t : ℝ))).sub hlim).eventually
    (lt_mem_nhds (show ((t : ℝ) - s₀) / 2 < (t : ℝ) - s₀ by linarith))
  exact h.mono fun _ hi => hi.le

end Bamler.MetricFlow

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelAmbientApproximation
import RicciFlow.Bamler.MetricFlow.AmbientFamily
import RicciFlow.Bamler.MetricFlow.TimeContinuity
import RicciFlow.Bamler.MetricFlow.ConjugateWitness
import RicciFlow.Topology.MetricSpace.AmbientPointLimits
/-! # Paired future approximation
Journal Proposition 4.14 has two explicit boundary qualifications here: an
actual point at the first future time, and left accumulation for natural
space-time convergence. The transport and distance limits need no left
accumulation. A single ambient family is chosen before all support points.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Mean convergence supplies one ambient family before all supported point approximations. -/
theorem ConjugateHeatFlow.exists_ambient_and_point_approximations
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (s : I) (t : ℕ → I) (hst : ∀ n, s ≤ t n)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ)))
    (hfin : ∀ a, metricVariance (μ.probability a : Measure (F.Slice a)) (μ.probability a) ≠ ∞)
    (hm : Tendsto (fun n => (metricMeanDistance (μ.probability (t n) : Measure (F.Slice (t n)))
      (μ.probability (t n))).toReal) atTop
      (𝓝 (metricMeanDistance (μ.probability s : Measure (F.Slice s)) (μ.probability s)).toReal)) :
    ∃ e : ∀ n, Metric.CommonEmbedding (F.Slice s) (F.Slice (t n)),
      ∀ x ∈ (μ.probability s : Measure (F.Slice s)).support,
      ∃ y : ∀ n, F.Slice (t n),
        Tendsto (fun n => wassersteinOnePrimal
          (F.kernelProbability s (t n) (hst n) (y n))
          (Measure.dirac x).toProbabilityMeasure) atTop (𝓝 0) ∧
        Tendsto (fun n => dist ((e n).left x) ((e n).right (y n))) atTop (𝓝 0) := by
  let err : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have herr : ∀ n, err n ≠ 0 := by intro n; dsimp [err]; positivity
  have herr0 : Tendsto err atTop (𝓝 0) := by
    simpa only [err, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hgap : Tendsto (fun n =>
      (metricMeanDistance (μ.probability (t n) : Measure (F.Slice (t n)))
        (μ.probability (t n))).toReal -
      (metricMeanDistance (μ.probability s : Measure (F.Slice s))
        (μ.probability s)).toReal) atTop (𝓝 0) := by
    simpa only [sub_self] using hm.sub (tendsto_const_nhds (x := (metricMeanDistance
      (μ.probability s : Measure (F.Slice s)) (μ.probability s)).toReal))
  obtain ⟨e, he⟩ := μ.exists_ambient_family_tendsto_cost_forall F hF s hfin
    atTop (fun _ => s) t hst tendsto_const_nhds ht
    (Eventually.of_forall hst) hgap err herr herr0
  exact ⟨e, fun x hx => μ.exists_tendsto_kernel_and_ambient F hF s t hst ht e
    (he μ hfin subset_rfl) x hx⟩

/-- Two supported points have paired future approximations with distance convergence. -/
theorem ConjugateHeatFlow.exists_two_point_approximations
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (s : I) (t : ℕ → I) (hst : ∀ n, s ≤ t n)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ)))
    (hfin : ∀ a, metricVariance (μ.probability a : Measure (F.Slice a)) (μ.probability a) ≠ ∞)
    (hm : Tendsto (fun n => (metricMeanDistance (μ.probability (t n) : Measure (F.Slice (t n)))
      (μ.probability (t n))).toReal) atTop
      (𝓝 (metricMeanDistance (μ.probability s : Measure (F.Slice s)) (μ.probability s)).toReal))
    (x₁ x₂ : F.Slice s)
    (hx₁ : x₁ ∈ (μ.probability s : Measure (F.Slice s)).support)
    (hx₂ : x₂ ∈ (μ.probability s : Measure (F.Slice s)).support) :
    ∃ y₁ y₂ : ∀ n, F.Slice (t n),
      Tendsto (fun n => wassersteinOnePrimal (F.kernelProbability s (t n) (hst n) (y₁ n))
        (Measure.dirac x₁).toProbabilityMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => wassersteinOnePrimal (F.kernelProbability s (t n) (hst n) (y₂ n))
        (Measure.dirac x₂).toProbabilityMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => dist (y₁ n) (y₂ n)) atTop (𝓝 (dist x₁ x₂)) := by
  obtain ⟨e, he⟩ := μ.exists_ambient_and_point_approximations F hF s t hst ht hfin hm
  obtain ⟨y₁, hw₁, he₁⟩ := he x₁ hx₁
  obtain ⟨y₂, hw₂, he₂⟩ := he x₂ hx₂
  exact ⟨y₁, y₂, hw₁, hw₂,
    Metric.CommonEmbedding.tendsto_dist_of_ambient_approximations e x₁ x₂ y₁ y₂ he₁ he₂⟩

/-- An actual future source supplies paired intrinsic-support approximations. -/
theorem exists_two_point_approximations_of_futureContinuous_of_terminal
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (s T : I) (hsT : s < T) (hc : F.IsFutureContinuousAt s)
    (t : ℕ → I) (hst : ∀ n, s ≤ t n) (htT : ∀ n, t n ≤ T)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ)))
    (w : F.Slice T) (x₁ x₂ : F.Slice s)
    (hx₁ : x₁ ∈ F.sliceSupport s) (hx₂ : x₂ ∈ F.sliceSupport s) :
    ∃ y₁ y₂ : ∀ n, F.Slice (t n),
      Tendsto (fun n => wassersteinOnePrimal (F.kernelProbability s (t n) (hst n) (y₁ n))
        (Measure.dirac x₁).toProbabilityMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => wassersteinOnePrimal (F.kernelProbability s (t n) (hst n) (y₂ n))
        (Measure.dirac x₂).toProbabilityMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => dist (y₁ n) (y₂ n)) atTop (𝓝 (dist x₁ x₂)) := by
  let J := I ∩ Icc (s : ℝ) (T : ℝ)
  have hJI : J ⊆ I := inter_subset_left
  let G := F.restrict hJI
  let s' : J := ⟨s, s.property, le_rfl, hsT.le⟩
  let t' : ℕ → J := fun n => ⟨t n, (t n).property, hst n, htT n⟩
  let μ₀ := F.conjugateHeatKernel T w
  let μ : G.ConjugateHeatFlow :=
    ⟨fun a => μ₀.probability ⟨a, a.property.1, a.property.2.2⟩,
      fun a b hab => μ₀.reproduction
        ⟨a, a.property.1, a.property.2.2⟩ ⟨b, b.property.1, b.property.2.2⟩ hab⟩
  have hfin : ∀ a, metricVariance (μ.probability a : Measure (G.Slice a))
      (μ.probability a) ≠ ∞ :=
    fun a => F.conjugateHeatKernel_variance_ne_top hF T w
      ⟨a, a.property.1, a.property.2.2⟩
  have hJP : J ⊆ I ∩ Ici (s : ℝ) := fun a ha => ⟨ha.1, ha.2.1⟩
  have hm : ContinuousAt (fun a => (metricMeanDistance
      (μ.probability a : Measure (G.Slice a)) (μ.probability a)).toReal) s' :=
    hc J hJP s'.property μ hfin
  have hsupp : (μ.probability s' : Measure (G.Slice s')).support = F.sliceSupport s := by
    exact F.conjugateHeatKernel_support T w ⟨s, s.property, hsT.le⟩ hsT
  obtain ⟨y₁, y₂, hw₁, hw₂, hd⟩ := μ.exists_two_point_approximations G
    (hF.restrict F hJI) s' t' hst ht hfin
    (hm.tendsto.comp (tendsto_subtype_rng.mpr ht))
    x₁ x₂ (hsupp.symm ▸ hx₁) (hsupp.symm ▸ hx₂)
  exact ⟨y₁, y₂, hw₁, hw₂, hd⟩

/-- A decreasing time sequence needs only an actual point at its first time. -/
theorem exists_two_point_approximations_of_futureContinuous_of_antitone
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (s : I) (hc : F.IsFutureContinuousAt s)
    (t : ℕ → I) (hmono : Antitone t) (hst : ∀ n, s ≤ t n)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ)))
    (w : F.Slice (t 0)) (x₁ x₂ : F.Slice s)
    (hx₁ : x₁ ∈ F.sliceSupport s) (hx₂ : x₂ ∈ F.sliceSupport s) :
    ∃ y₁ y₂ : ∀ n, F.Slice (t n),
      Tendsto (fun n => wassersteinOnePrimal (F.kernelProbability s (t n) (hst n) (y₁ n))
        (Measure.dirac x₁).toProbabilityMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => wassersteinOnePrimal (F.kernelProbability s (t n) (hst n) (y₂ n))
        (Measure.dirac x₂).toProbabilityMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => dist (y₁ n) (y₂ n)) atTop (𝓝 (dist x₁ x₂)) := by
  by_cases heq : s = t 0
  · have htime (n : ℕ) : t n = s := le_antisymm
      (by simpa only [← heq] using hmono (Nat.zero_le n)) (hst n)
    have hex (n : ℕ) : ∃ y₁ y₂ : F.Slice (t n),
        wassersteinOnePrimal (F.kernelProbability s (t n) (hst n) y₁)
          (Measure.dirac x₁).toProbabilityMeasure = 0 ∧
        wassersteinOnePrimal (F.kernelProbability s (t n) (hst n) y₂)
          (Measure.dirac x₂).toProbabilityMeasure = 0 ∧
        dist y₁ y₂ = dist x₁ x₂ := by
      rcases htime n with hh
      cases hh
      exact ⟨x₁, x₂, by rw [F.kernelProbability_self, wassersteinOnePrimal_self],
        by rw [F.kernelProbability_self, wassersteinOnePrimal_self], rfl⟩
    choose y₁ y₂ hw₁ hw₂ hd using hex
    refine ⟨y₁, y₂, ?_, ?_, ?_⟩
    · simpa only [hw₁] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    · simpa only [hw₂] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    · simpa only [hd] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => dist x₁ x₂) atTop (𝓝 (dist x₁ x₂)))
  · exact F.exists_two_point_approximations_of_futureContinuous_of_terminal hF s (t 0)
      (lt_of_le_of_ne (hst 0) heq) hc t hst (fun n => hmono (Nat.zero_le n))
      ht w x₁ x₂ hx₁ hx₂

/-- Paired future approximation with natural convergence at a left-accumulation time. -/
theorem exists_two_point_spaceTime_approximations_of_futureContinuous
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (s : I) (hc : F.IsFutureContinuousAt s) (hs : IsLeftAccumulationTime I s)
    (t : ℕ → I) (hmono : Antitone t) (hst : ∀ n, s ≤ t n)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (s : ℝ)))
    (w : F.Slice (t 0)) (x₁ x₂ : F.Slice s)
    (hx₁ : x₁ ∈ F.sliceSupport s) (hx₂ : x₂ ∈ F.sliceSupport s) :
    ∃ y₁ y₂ : ∀ n, F.Slice (t n),
      Tendsto (fun n => wassersteinOnePrimal (F.kernelProbability s (t n) (hst n) (y₁ n))
        (Measure.dirac x₁).toProbabilityMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => wassersteinOnePrimal (F.kernelProbability s (t n) (hst n) (y₂ n))
        (Measure.dirac x₂).toProbabilityMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => dist (y₁ n) (y₂ n)) atTop (𝓝 (dist x₁ x₂)) ∧
      Tendsto (fun n => (⟨t n, y₁ n⟩ : F.SpaceTime)) atTop (𝓝 (⟨s, x₁⟩ : F.SpaceTime)) ∧
      Tendsto (fun n => (⟨t n, y₂ n⟩ : F.SpaceTime)) atTop (𝓝 (⟨s, x₂⟩ : F.SpaceTime)) := by
  obtain ⟨y₁, y₂, hw₁, hw₂, hd⟩ :=
    F.exists_two_point_approximations_of_futureContinuous_of_antitone
      hF s hc t hmono hst ht w x₁ x₂ hx₁ hx₂
  refine ⟨y₁, y₂, hw₁, hw₂, hd, ?_, ?_⟩
  · exact F.tendsto_of_time_of_hasPastKernelLimit _ atTop ⟨s, x₁⟩ hs ht
      (F.hasPastKernelLimit_of_kernel_dirac_tendsto _ atTop ⟨s, x₁⟩ hst hw₁)
  · exact F.tendsto_of_time_of_hasPastKernelLimit _ atTop ⟨s, x₂⟩ hs ht
      (F.hasPastKernelLimit_of_kernel_dirac_tendsto _ atTop ⟨s, x₂⟩ hst hw₂)
end Bamler.MetricFlow

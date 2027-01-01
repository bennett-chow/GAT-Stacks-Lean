/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMetric
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMap

/-! # Two point sequences with a common within-`C` limit: a common good time

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 6.7 (convergence of conjugate heat
flows within a correspondence, outside exceptional time sets of small measure), Definition 6.10
(kernel form of the convergence of points) and the monotonicity of `W₁` under the conjugate heat
flow (Bamler II, Proposition 3.24(b), the defining property of metric flows used through
`ConjugateHeatFlow.wassersteinOnePrimal_le`).

Generic pieces for comparing the backward kernels of two sequences of points that converge
within a correspondence to the same limit point:

* `ConjugateFlowConvergesWithin.eventually_exceptional`: along the sequence, outside an
  exceptional time set of measure `< δ`, the embedded probabilities are `ε`-close in `W₁`;
* `exists_mem_Icc_not_mem_of_volume_lt`: two sets of measure `< (b - a) / 2` miss a common
  point of `[a, b]`;
* `wassersteinOnePrimal_le_of_map_le`: two probabilities of one complete separable slice both
  `ε`-close, after an isometric embedding, to one ambient probability are `2ε`-close;
* `MetricFlow.wassersteinOnePrimal_kernelProbability_mono`: the `W₁`-distance between the
  backward kernels of two points (at possibly different terminal times) is nondecreasing in
  the earlier time;
* `MetricFlow.ConjugateHeatFlow.wassersteinOnePrimal_kernel_val_le`: the `W₁`-distance of the
  original backward kernels is at most that of the kernels of the support flow.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology
universe u v

namespace Bamler.MetricFlow.Correspondence

variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

/-- **Good times along a within-`C` convergence on `[a, b]`.** For every `δ > 0` and `ε > 0`,
eventually there is a set of times of measure `< δ` outside which every limit time of
`[a, b] ∩ A` is a common time at which the embedded probabilities are `ε`-close in `W₁`. -/
theorem ConjugateFlowConvergesWithin.eventually_exceptional {C : Correspondence.{u, v} F A}
    {S : Option ℕ → Set ℝ} {hS : ∀ o, S o ⊆ I o}
    {μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow} {a b : ℝ} {J : Set ℝ}
    (h : ConjugateFlowConvergesWithin
      (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)) S hS μ J)
    {δ : ℝ≥0∞} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ E : Set ℝ, volume E < δ ∧ ∀ τ ∈ S none, τ ∈ A → τ ∈ Icc a b → τ ∉ E →
      ∃ (hn : τ ∈ S (some n)) (h₀ : τ ∈ S none) (hc : τ ∈ C.commonTimes (some n) none),
        wassersteinOnePrimal
          (((μ (some n)).probability ⟨τ, hn⟩).map (C.embedding (some n) ⟨τ, hc.1⟩))
          (((μ none).probability ⟨τ, h₀⟩).map (C.embedding none ⟨τ, hc.2⟩)) ≤ ε := by
  obtain ⟨-, -, E, -, hev, hvol, hW⟩ := h
  filter_upwards [hev, hvol.eventually_lt_const hδ, hW ε hε] with n hn hv hw
  refine ⟨E n, hv, fun τ hτ hA hab hE => ?_⟩
  have hmem : τ ∈ (S none ∩ (A ∩ Icc a b)) \ E n := ⟨⟨hτ, hA, hab⟩, hE⟩
  have hsome : τ ∈ S (some n) := by
    rw [← hn.2.1] at hmem
    exact hmem.1.1
  have hc := hn.2.2 hmem
  exact ⟨hsome, hτ, ⟨hc.1.1, hc.2.1⟩, hw τ hsome hτ hc hE⟩

end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlow

/-- Two sets of measure `< (b - a) / 2` miss a common point of `[a, b]`. -/
theorem exists_mem_Icc_not_mem_of_volume_lt {a b : ℝ} (hab : a < b) {E₁ E₂ : Set ℝ}
    (h₁ : volume E₁ < ENNReal.ofReal ((b - a) / 2))
    (h₂ : volume E₂ < ENNReal.ofReal ((b - a) / 2)) :
    ∃ τ ∈ Icc a b, τ ∉ E₁ ∧ τ ∉ E₂ := by
  by_contra hne
  push Not at hne
  have hsub : Icc a b ⊆ E₁ ∪ E₂ := by
    intro τ hτ
    by_cases h : τ ∈ E₁
    · exact Or.inl h
    · exact Or.inr (hne τ hτ h)
  have hlt : volume (Icc a b) < ENNReal.ofReal (b - a) := by
    calc
      volume (Icc a b) ≤ volume (E₁ ∪ E₂) := measure_mono hsub
      _ ≤ volume E₁ + volume E₂ := measure_union_le _ _
      _ < ENNReal.ofReal ((b - a) / 2) + ENNReal.ofReal ((b - a) / 2) :=
        ENNReal.add_lt_add h₁ h₂
      _ = ENNReal.ofReal (b - a) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        ring_nf
  rw [Real.volume_Icc] at hlt
  exact lt_irrefl _ hlt

/-- **Two probabilities near one embedded probability are near each other.** If two
probabilities of a complete separable space `X` are, after an isometric embedding `e` into
`W`, both within `ε` in `W₁` of the image of one probability of a complete separable `Y` under
an isometric embedding `e'`, then they are within `2ε` of each other in `X`. -/
theorem wassersteinOnePrimal_le_of_map_le {X Y W : Type*} [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [MetricSpace Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y] [MetricSpace W]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace W] [BorelSpace W]
    (μ₁ μ₂ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {e : X → W} {e' : Y → W}
    (he : Isometry e) (he' : Isometry e') {ε : ℝ≥0∞}
    (h₁ : wassersteinOnePrimal (μ₁.map e) (ν.map e') ≤ ε)
    (h₂ : wassersteinOnePrimal (μ₂.map e) (ν.map e') ≤ ε) :
    wassersteinOnePrimal μ₁ μ₂ ≤ 2 * ε := by
  have _ := UniformSpace.secondCountable_of_separable X
  rw [← wassersteinOnePrimal_map_eq_of_complete_source μ₁ μ₂ he]
  calc
    wassersteinOnePrimal (μ₁.map e) (μ₂.map e) ≤
        wassersteinOnePrimal (μ₁.map e) (ν.map e') + wassersteinOnePrimal (ν.map e') (μ₂.map e) :=
      wassersteinOnePrimal_map_triangle μ₁ ν μ₂ he he' he
    _ ≤ ε + ε := by
      gcongr
      rw [wassersteinOnePrimal_map_comm ν μ₂ he' he]
      exact h₂
    _ = 2 * ε := (two_mul ε).symm

/-- **`W₁` monotonicity for the backward kernels of two points.** For points `x₁, x₂` at times
`T₁, T₂` of a metric flow and times `s ≤ τ ≤ T₁, T₂`, the `W₁`-distance of their backward
kernels at `s` is at most that at `τ` (Bamler II, Proposition 3.24(b)). -/
theorem wassersteinOnePrimal_kernelProbability_mono {I : Set ℝ} (F : MetricFlow.{u} I)
    {T₁ T₂ : I} (x₁ : F.Slice T₁) (x₂ : F.Slice T₂) (s τ : I) (hsτ : s ≤ τ) (hτ₁ : τ ≤ T₁)
    (hτ₂ : τ ≤ T₂) :
    wassersteinOnePrimal (F.kernelProbability s T₁ (hsτ.trans hτ₁) x₁)
        (F.kernelProbability s T₂ (hsτ.trans hτ₂) x₂) ≤
      wassersteinOnePrimal (F.kernelProbability τ T₁ hτ₁ x₁)
        (F.kernelProbability τ T₂ hτ₂ x₂) := by
  have hS : I ∩ Iic (τ : ℝ) ⊆ I := inter_subset_left
  have h₁ : ∀ r ∈ I ∩ Iic (τ : ℝ), r ≤ (T₁ : ℝ) := fun r hr => hr.2.trans hτ₁
  have h₂ : ∀ r ∈ I ∩ Iic (τ : ℝ), r ≤ (T₂ : ℝ) := fun r hr => hr.2.trans hτ₂
  exact ConjugateHeatFlow.wassersteinOnePrimal_le (F.restrict hS)
    (kernelFlowFrom F T₁ x₁ hS h₁) (kernelFlowFrom F T₂ x₂ hS h₂)
    ⟨s, s.2, show (s : ℝ) ≤ τ from hsτ⟩ ⟨τ, τ.2, show (τ : ℝ) ≤ τ from le_rfl⟩
    hsτ

/-- **Original kernels are no farther apart than support kernels.** For a conjugate heat flow
`μ` of `F` and points `x, y` of the support flow, the `W₁`-distance of the original backward
kernels of `x, y` is at most that of their kernels in the support flow. -/
theorem ConjugateHeatFlow.wassersteinOnePrimal_kernel_val_le {I : Set ℝ} {F : MetricFlow.{u} I}
    (μ : F.ConjugateHeatFlow) {s T₁ T₂ : I} (h₁ : s ≤ T₁) (h₂ : s ≤ T₂)
    (x : μ.restrictSupport.Slice T₁) (y : μ.restrictSupport.Slice T₂) :
    wassersteinOnePrimal (F.kernelProbability s T₁ h₁ x.val)
        (F.kernelProbability s T₂ h₂ y.val) ≤
      wassersteinOnePrimal (μ.restrictSupport.kernelProbability s T₁ h₁ x)
        (μ.restrictSupport.kernelProbability s T₂ h₂ y) := by
  have _ := UniformSpace.secondCountable_of_separable (F.Slice s)
  have hmap : ∀ (T : I) (hT : s ≤ T) (z : μ.restrictSupport.Slice T),
      (μ.restrictSupport.kernelProbability s T hT z).map Subtype.val =
        F.kernelProbability s T hT z.val := fun T hT z =>
    Subtype.ext (μ.restrictSupport_map_kernel s T hT z)
  rw [← hmap T₁ h₁ x, ← hmap T₂ h₂ y]
  simpa only [ENNReal.coe_one, one_mul] using
    wassersteinOnePrimal_map_le _ _ (μ.restrictSupport_isometry s).lipschitzWith

end Bamler.MetricFlow

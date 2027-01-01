/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactness
/-! # Compactness of sequences of points under a ball-mass bound
Journal Theorem 6.20 (Bamler, Invent. Math. 233, 2023, pp. 1219–1221) assumes a uniform bound
`d_{W₁}(δ_{xᵢ}, μⁱ_{tᵢ}) ≤ D` on the transport distance of the points to the distinguished
conjugate heat flows. The journal proof uses this bound only through Markov's inequality, in
Claim 6.20.1, to obtain `μⁱ_{tᵢ}(B(xᵢ, 2D)) ≥ 1/2`. The theorem holds under the weaker hypothesis
that, for some radius `R` and some mass `m > 0`, eventually `μⁱ_{tᵢ}(B(xᵢ, R)) ≥ m`; the
conclusion is unchanged.

The proofs are in `KernelFlowCompactness`, under the ball-mass hypothesis: journal Claim 6.20.1
(`exists_kernelRowsTendsto_of_ballMass`), journal Theorem 6.20 for the family `kernelFlows`
(`ConvergesWithinOnCompacts.exists_kernelFlows_limit_of_ballMass`), and the Markov step
(`eventually_le_measure_ball_of_wassersteinOnePrimal_le`), from which the forms with the journal's
transport bound follow. This module states Theorem 6.20 under the ball-mass bound with the family
of kernel flows written by cases on the index:

* `ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_indexed_of_ballMass`, for a time function
  `τ` of the indices; the specializations
  `ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_of_ballMass` (real limit time) and
  `ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_of_mem_times_of_ballMass` (actual limit
  time).
* `ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_indexed_of_wassersteinOnePrimal_le`:
  deprecated duplicate of `ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_indexed`.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
noncomputable section

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- **Journal Theorem 6.20 under a ball-mass bound** (compactness of sequences of points), for a
time function `τ` of the indices. Let metric flow pairs over an interval limit domain converge
within a correspondence on compact time-intervals, uniformly over `J`, all flows being
`H`-concentrated. Let points `x n` at times `ts n → τ none` eventually carry mass at least
`m > 0` of the distinguished probabilities in the balls of a fixed radius `R`, where
`τ (some n) = ts n`, the limit time `τ none` lies in the limit domain `I none` (it need not be a
time of the limit pair), and the limit domain contains a time before `τ none`. Then along a
subsequence `κ` there is a conjugate heat flow `μ` on the open past of `τ none` in the limit flow
such that
* (6.29) its variance at every time `s` is at most `H (τ none - s)`;
* (6.30) the backward kernel flows of the points `x (κ k)` on the open pasts of their times
  converge to `μ` within the reindexed correspondence on compact time-intervals, uniformly
  over `J`.

The journal's transport bound `d_{W₁}(δ_{xᵢ}, μⁱ_{tᵢ}) ≤ D` gives the ball-mass bound with
`m = 1/2` (`eventually_le_measure_ball_of_wassersteinOnePrimal_le`). This is
`ConvergesWithinOnCompacts.exists_kernelFlows_limit_of_ballMass`, with the family of kernel
flows written by cases on the index. -/
theorem ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_indexed_of_ballMass
    (hI : (I none).OrdConnected) {J : Set ℝ} (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) (ts : ∀ n, (P (some n)).times)
    {τ : Option ℕ → ℝ} (hτ : ∀ n, τ (some n) = ts n)
    (ht : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 (τ none))) (hτI : τ none ∈ I none)
    (hpast : ∃ s ∈ I none, s < τ none) (x : ∀ n, (P (some n)).flow.Slice (ts n))
    {R : ℝ} {m : ℝ≥0∞} (hm : 0 < m)
    (hball : ∀ᶠ n in atTop, m ≤ ((P (some n)).conjugate.probability (ts n) :
      Measure ((P (some n)).flow.Slice (ts n))) (Metric.ball (x n) R)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((P none).flow.restrict (inter_subset_left :
        (P none).times ∩ Iio (τ none) ⊆ (P none).times)).ConjugateHeatFlow,
      (∀ s, metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
        ENNReal.ofReal (H * (τ none - s))) ∧
      ConjugateFlowConvergesWithinOnCompacts (C.reindex (Option.map κ))
        (fun o => (P (o.map κ)).times ∩ Iio (τ (o.map κ))) (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom (P (some (κ k))).flow (ts (κ k)) (x (κ k))
              inter_subset_left fun _ hs => (hs.2.trans_eq (hτ (κ k))).le) J := by
  obtain ⟨κ, hκ, μ, hvar, hconv⟩ := h.exists_kernelFlows_limit_of_ballMass hI hH ts hτ ht hτI
    hpast x hm hball
  exact ⟨κ, hκ, μ, hvar, hconv.congr_flows fun o => by cases o <;> rfl⟩

/-- **Journal Theorem 6.20 under a ball-mass bound**, for a real limit time `tlim` of the limit
domain (not necessarily a time of the limit pair): the special case of
`ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_indexed_of_ballMass` with
`τ none = tlim`. -/
theorem ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_of_ballMass
    (hI : (I none).OrdConnected) {J : Set ℝ} (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) (ts : ∀ n, (P (some n)).times) {tlim : ℝ}
    (ht : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 tlim)) (htlim : tlim ∈ I none)
    (hpast : ∃ s ∈ I none, s < tlim) (x : ∀ n, (P (some n)).flow.Slice (ts n))
    {R : ℝ} {m : ℝ≥0∞} (hm : 0 < m)
    (hball : ∀ᶠ n in atTop, m ≤ ((P (some n)).conjugate.probability (ts n) :
      Measure ((P (some n)).flow.Slice (ts n))) (Metric.ball (x n) R)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((P none).flow.restrict (inter_subset_left :
        (P none).times ∩ Iio tlim ⊆ (P none).times)).ConjugateHeatFlow,
      (∀ s, metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
        ENNReal.ofReal (H * (tlim - s))) ∧
      ConjugateFlowConvergesWithinOnCompacts (C.reindex (Option.map κ))
        (fun o => (P (o.map κ)).times ∩ Iio ((o.map κ).elim tlim fun n => (ts n : ℝ)))
        (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom (P (some (κ k))).flow (ts (κ k)) (x (κ k))
              inter_subset_left fun _ hs => hs.2.le) J :=
  h.exists_kernelFlowFrom_limit_indexed_of_ballMass hI hH ts
    (τ := fun o => o.elim tlim fun n => (ts n : ℝ)) (fun _ => rfl) ht htlim hpast x hm hball

/-- **Journal Theorem 6.20 under a ball-mass bound**, when the limit time is an actual time
`t none` of the limit pair: the special case of
`ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_of_ballMass` with `tlim = t none` and
`ts n = t (some n)`. -/
theorem ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_of_mem_times_of_ballMass
    (hI : (I none).OrdConnected) {J : Set ℝ} (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) (t : ∀ o, (P o).times)
    (ht : Tendsto (fun n => (t (some n) : ℝ)) atTop (𝓝 (t none)))
    (hpast : ∃ s ∈ I none, s < t none) (x : ∀ n, (P (some n)).flow.Slice (t (some n)))
    {R : ℝ} {m : ℝ≥0∞} (hm : 0 < m)
    (hball : ∀ᶠ n in atTop, m ≤ ((P (some n)).conjugate.probability (t (some n)) :
      Measure ((P (some n)).flow.Slice (t (some n)))) (Metric.ball (x n) R)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((P none).flow.restrict (inter_subset_left :
        (P none).times ∩ Iio (t none : ℝ) ⊆ (P none).times)).ConjugateHeatFlow,
      (∀ s, metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
        ENNReal.ofReal (H * (t none - s))) ∧
      ConjugateFlowConvergesWithinOnCompacts (C.reindex (Option.map κ))
        (fun o => (P (o.map κ)).times ∩ Iio (t (o.map κ) : ℝ)) (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom (P (some (κ k))).flow (t (some (κ k))) (x (κ k))
              inter_subset_left fun _ hs => hs.2.le) J :=
  h.exists_kernelFlowFrom_limit_indexed_of_ballMass hI hH (fun n => t (some n))
    (τ := fun o => (t o : ℝ)) (fun _ => rfl) ht ((P none).subset (t none).2) hpast x hm hball

/-- **Journal Theorem 6.20 with the journal's transport bound** (deprecated duplicate). The
statement is that of `ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_indexed`, up to the
name of the auxiliary matcher of the family of kernel flows (review R-83, A3), which is the only
difference recorded by `+typeChanged`; use that theorem. -/
@[deprecated ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_indexed +typeChanged
  (since := "2026-10-31")]
theorem ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_indexed_of_wassersteinOnePrimal_le
    (hI : (I none).OrdConnected) {J : Set ℝ} (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) (ts : ∀ n, (P (some n)).times)
    {τ : Option ℕ → ℝ} (hτ : ∀ n, τ (some n) = ts n)
    (ht : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝 (τ none))) (hτI : τ none ∈ I none)
    (hpast : ∃ s ∈ I none, s < τ none) (x : ∀ n, (P (some n)).flow.Slice (ts n))
    {D : ℝ} (hD : ∀ n, wassersteinOnePrimal (Measure.dirac (x n)).toProbabilityMeasure
      ((P (some n)).conjugate.probability (ts n)) ≤ ENNReal.ofReal D) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : ((P none).flow.restrict (inter_subset_left :
        (P none).times ∩ Iio (τ none) ⊆ (P none).times)).ConjugateHeatFlow,
      (∀ s, metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
        ENNReal.ofReal (H * (τ none - s))) ∧
      ConjugateFlowConvergesWithinOnCompacts (C.reindex (Option.map κ))
        (fun o => (P (o.map κ)).times ∩ Iio (τ (o.map κ))) (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom (P (some (κ k))).flow (ts (κ k)) (x (κ k))
              inter_subset_left fun _ hs => (hs.2.trans_eq (hτ (κ k))).le) J :=
  h.exists_kernelFlowFrom_limit_indexed hI hH ts hτ ht hτI hpast x hD

end Bamler.MetricFlowPair

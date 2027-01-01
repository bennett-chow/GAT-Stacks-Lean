/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingOptimal
import RicciFlow.MeasureTheory.WassersteinOne.CauchyConvergence
import RicciFlow.MeasureTheory.WassersteinP.Metric

/-!
# Optimal couplings, lower semicontinuity and completeness for `W_p`

On a complete separable metric space the infimum defining the primal
`p`-Wasserstein distance is attained, for every positive real exponent. The
distance is lower semicontinuous for weak convergence of both marginals:
subsequences of optimal couplings converge weakly to couplings of the limits,
and the portmanteau theorem bounds the continuous nonnegative cost `d ^ p`.

For `1 ≤ p`, a `p`-transport Cauchy sequence is first-moment Cauchy, hence
converges weakly by completeness of the first-moment distance; lower
semicontinuity then upgrades this to convergence in the `p`-transport distance.
This is the completeness part of journal Proposition 2.3. Infinite distances
are kept and no finite-moment hypothesis is imposed; the set of probability
measures of finite `p`-th moment is closed under `p`-transport limits.
-/

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- The real cost `d ^ p` is the extended `p`-th power cost. -/
private theorem ofReal_dist_rpow {X : Type*} [PseudoMetricSpace X] {p : ℝ} (hp : 0 < p)
    (z : X × X) : ENNReal.ofReal (dist z.1 z.2 ^ p) = edist z.1 z.2 ^ p := by
  rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le, ← edist_dist]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]

/-- On a complete separable metric space the primal `p`-transport infimum is
attained by an actual coupling, for every positive real exponent. -/
theorem exists_isCoupling_rpow_cost_eq {p : ℝ} (hp : 0 < p) (μ ν : ProbabilityMeasure X) :
    ∃ q : Measure (X × X), q.IsCoupling (μ : Measure X) (ν : Measure X) ∧
      (∫⁻ z, edist z.1 z.2 ^ p ∂q) ^ (1 / p) = wassersteinPrimal p μ ν := by
  obtain ⟨q, hq, hmin⟩ := exists_isCoupling_min_lintegral μ ν
    (c := fun z : X × X => dist z.1 z.2 ^ p)
    (continuous_dist.rpow_const fun _ => Or.inr hp.le)
    (fun _ => Real.rpow_nonneg dist_nonneg _)
  simp only [ofReal_dist_rpow hp] at hmin
  refine ⟨q, hq, le_antisymm ?_ (wassersteinPrimal_le_cost hp.le μ ν hq)⟩
  exact ENNReal.rpow_le_rpow (le_iInf fun q' => le_iInf fun hq' => hmin q' hq')
    (one_div_nonneg.mpr hp.le)

/-- An eventual `p`-transport bound passes to weak limits of both marginals, for
every positive real exponent. -/
theorem wassersteinPrimal_le_of_tendsto {p : ℝ} (hp : 0 < p)
    {μs νs : ℕ → ProbabilityMeasure X} {μ ν : ProbabilityMeasure X} {C : ℝ≥0∞}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hC : ∀ᶠ n in atTop, wassersteinPrimal p (μs n) (νs n) ≤ C) :
    wassersteinPrimal p μ ν ≤ C := by
  choose qs hqs hcost using fun n => exists_isCoupling_rpow_cost_eq hp (μs n) (νs n)
  let qprob (n : ℕ) : ProbabilityMeasure (X × X) :=
    ⟨qs n, (hqs n).isProbabilityMeasure⟩
  obtain ⟨q, φ, hφ, hq, hcouple⟩ :=
    exists_subseq_tendsto_of_isCoupling qprob hμ hν hqs
  have hlim : (∫⁻ z, edist z.1 z.2 ^ p ∂(q : Measure (X × X))) ≤
      atTop.liminf (fun n => ∫⁻ z, edist z.1 z.2 ^ p ∂(qs (φ n))) := by
    have hh := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (f := fun z : X × X => dist z.1 z.2 ^ p)
      (continuous_dist.rpow_const fun _ => Or.inr hp.le)
      (fun _ => Real.rpow_nonneg dist_nonneg _)
      (fun G hG => le_liminf_measure_open_of_tendsto hq hG)
    change (∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂(q : Measure (X × X))) ≤
      atTop.liminf (fun n => ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂(qs (φ n))) at hh
    simpa only [ofReal_dist_rpow hp] using hh
  have hb : ∀ᶠ n in atTop, ∫⁻ z, edist z.1 z.2 ^ p ∂(qs (φ n)) ≤ C ^ p := by
    filter_upwards [hφ.tendsto_atTop.eventually hC] with n hn
    rw [← hcost, one_div, ENNReal.rpow_inv_le_iff hp] at hn
    exact hn
  calc
    _ ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂(q : Measure (X × X))) ^ (1 / p) :=
      wassersteinPrimal_le_cost hp.le μ ν hcouple
    _ ≤ (C ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (hlim.trans (liminf_le_of_frequently_le hb.frequently))
        (one_div_nonneg.mpr hp.le)
    _ = C := by rw [one_div, ENNReal.rpow_rpow_inv hp.ne']

/-- The primal `p`-transport distance is lower semicontinuous in its two weak
marginals, for every positive real exponent. -/
theorem lowerSemicontinuous_wassersteinPrimal {p : ℝ} (hp : 0 < p) :
    LowerSemicontinuous (fun z : ProbabilityMeasure X × ProbabilityMeasure X =>
      wassersteinPrimal p z.1 z.2) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro c
  apply isSeqClosed_iff_isClosed.mp
  intro zs z hz hconv
  exact wassersteinPrimal_le_of_tendsto hp ((continuous_fst.tendsto z).comp hconv)
    ((continuous_snd.tendsto z).comp hconv) (Eventually.of_forall hz)

/-- **Completeness (journal Proposition 2.3).** For every real `1 ≤ p`, every
`p`-transport Cauchy sequence on a complete separable metric space has a
probability limit in both the weak and the `p`-transport topologies. -/
theorem exists_tendsto_wassersteinPrimal_of_cauchy {p : ℝ} (hp : 1 ≤ p)
    (μs : ℕ → ProbabilityMeasure X)
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      wassersteinPrimal p (μs m) (μs n) < ε) :
    ∃ μ : ProbabilityMeasure X, Tendsto μs atTop (𝓝 μ) ∧
      Tendsto (fun n => wassersteinPrimal p (μs n) μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨μ, hμ, -⟩ := exists_tendsto_wassersteinOnePrimal_of_cauchy μs fun ε hε => by
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun m hm n hn =>
      (wassersteinOnePrimal_le_wassersteinPrimal hp _ _).trans_lt (hN m hm n hn)⟩
  refine ⟨μ, hμ, ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hc ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  apply wassersteinPrimal_le_of_tendsto hp0 (μs := fun _ => μs n) tendsto_const_nhds hμ
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (hN n hn m hm).le

/-- The probability measures of finite `p`-th moment are closed under
`p`-transport limits, for every real `1 ≤ p`. -/
theorem wassersteinPrimal_dirac_ne_top_of_tendsto {p : ℝ} (hp : 1 ≤ p)
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} {x₀ : X}
    (hμ : Tendsto (fun n => wassersteinPrimal p (μs n) μ) atTop (𝓝 0))
    (hfin : ∃ᶠ n in atTop,
      wassersteinPrimal p (μs n) (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    wassersteinPrimal p μ (Measure.dirac x₀).toProbabilityMeasure ≠ ∞ := by
  obtain ⟨n, hn1, hnfin⟩ :=
    ((hμ.eventually (gt_mem_nhds one_pos)).and_frequently hfin).exists
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨(hn1.trans ENNReal.one_lt_top).ne, hnfin⟩)
  exact (wassersteinPrimal_triangle hp _ (μs n) _).trans_eq
    (by rw [wassersteinPrimal_comm p μ (μs n)])

/-- **Completeness of `P_p(X)`.** For every real `1 ≤ p`, a `p`-transport Cauchy
sequence of probability measures of finite `p`-th moment converges, weakly and
in `p`-transport, to a probability measure of finite `p`-th moment. -/
theorem exists_tendsto_wassersteinPrimal_of_cauchy_of_dirac_ne_top {p : ℝ} (hp : 1 ≤ p)
    (μs : ℕ → ProbabilityMeasure X) {x₀ : X}
    (hfin : ∀ n, wassersteinPrimal p (μs n) (Measure.dirac x₀).toProbabilityMeasure ≠ ∞)
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      wassersteinPrimal p (μs m) (μs n) < ε) :
    ∃ μ : ProbabilityMeasure X,
      wassersteinPrimal p μ (Measure.dirac x₀).toProbabilityMeasure ≠ ∞ ∧
      Tendsto μs atTop (𝓝 μ) ∧
      Tendsto (fun n => wassersteinPrimal p (μs n) μ) atTop (𝓝 0) := by
  obtain ⟨μ, hweak, hμ⟩ := exists_tendsto_wassersteinPrimal_of_cauchy hp μs hc
  exact ⟨μ, wassersteinPrimal_dirac_ne_top_of_tendsto hp hμ (Frequently.of_forall hfin),
    hweak, hμ⟩

end MeasureTheory.ProbabilityMeasure

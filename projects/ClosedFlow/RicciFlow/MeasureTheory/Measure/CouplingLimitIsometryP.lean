/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingLimitIsometry
import RicciFlow.MeasureTheory.WassersteinP.PowerMean

/-!
# Limits of couplings with vanishing `p`-th power ambient cost

Journal Lemma 2.13 for every real exponent `1 ≤ p`. On each probability coupling
the first-moment ambient cost is at most the `p`-th root of the `p`-th power
cost (power-mean inequality), so vanishing `p`-th power costs force vanishing
first-moment costs and the case `p = 1` applies. No finite-moment hypothesis is
added; the cost integrals may be infinite for finitely many indices.
-/

open MeasureTheory ProbabilityMeasure Filter
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- **Journal Lemma 2.13.** If the `p`-th power ambient coupling costs tend to
zero for some real `1 ≤ p`, a subsequence of the couplings converges weakly to
the graph of a measure-preserving isometry, and corresponding points approach
each other in the varying ambients. -/
theorem exists_isometryEquiv_of_coupling_rpow_cost_tendsto_zero
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    [(μ : Measure X).IsOpenPosMeasure] [(ν : Measure Y).IsOpenPosMeasure]
    (Z : ℕ → Type*) [∀ n, MetricSpace (Z n)]
    (f : ∀ n, X → Z n) (g : ∀ n, Y → Z n)
    (hf : ∀ n, Isometry (f n)) (hg : ∀ n, Isometry (g n))
    (qs : ℕ → ProbabilityMeasure (X × Y))
    (hqs : ∀ n, (qs n : Measure (X × Y)).IsCoupling (μ : Measure X) (ν : Measure Y))
    {p : ℝ} (hp : 1 ≤ p)
    (hcost : Tendsto
      (fun n => ∫⁻ z, edist (f n z.1) (g n z.2) ^ p ∂(qs n : Measure (X × Y)))
      atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : X ≃ᵢ Y, μ.map e = ν ∧
      Tendsto (qs ∘ φ) atTop (𝓝 (μ.map (fun x => (x, e x)))) ∧
      ∀ x, Tendsto (fun n => dist (f (φ n) x) (g (φ n) (e x))) atTop (𝓝 0) := by
  have hp0 : 0 < 1 / p := one_div_pos.mpr (zero_lt_one.trans_le hp)
  have hroot : Tendsto
      (fun n => (∫⁻ z, edist (f n z.1) (g n z.2) ^ p ∂(qs n : Measure (X × Y))) ^ (1 / p))
      atTop (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos hp0, Function.comp_def] using
      ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp hcost
  refine exists_isometryEquiv_of_coupling_cost_tendsto_zero μ ν Z f g hf hg qs hqs ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hroot
    (fun _ => bot_le) fun n => ?_
  have hmeas : Continuous fun z : X × Y => edist (f n z.1) (g n z.2) :=
    ((hf n).continuous.comp continuous_fst).edist ((hg n).continuous.comp continuous_snd)
  exact lintegral_le_rpow_lintegral_rpow (qs n : Measure (X × Y))
    hmeas.measurable.aemeasurable hp

end MeasureTheory.ProbabilityMeasure

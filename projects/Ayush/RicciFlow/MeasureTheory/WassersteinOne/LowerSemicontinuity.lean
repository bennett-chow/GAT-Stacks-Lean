/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingConvergence
import RicciFlow.MeasureTheory.WassersteinOne.OptimalCoupling

/-!
# Weak lower semicontinuity of primal transport distance

Optimal plans have subsequential weak limits when their marginals converge.
Portmanteau for the nonnegative continuous distance cost gives the bound.
-/

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- An eventual transport-cost bound passes to weak limits of both marginals. -/
theorem wassersteinOnePrimal_le_of_tendsto
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    {μs νs : ℕ → ProbabilityMeasure X} {μ ν : ProbabilityMeasure X} {C : ℝ≥0∞}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hC : ∀ᶠ n in atTop, wassersteinOnePrimal (μs n) (νs n) ≤ C) :
    wassersteinOnePrimal μ ν ≤ C := by
  choose qs hqs hcost using fun n => exists_isCoupling_lintegral_edist_eq (μs n) (νs n)
  let qprob (n : ℕ) : ProbabilityMeasure (X × X) :=
    ⟨qs n, (hqs n).isProbabilityMeasure⟩
  obtain ⟨q, φ, hφ, hq, hcouple⟩ :=
    exists_subseq_tendsto_of_isCoupling qprob hμ hν hqs
  have hlim : (∫⁻ p, edist p.1 p.2 ∂(q : Measure (X × X))) ≤
      atTop.liminf (fun n => ∫⁻ p, edist p.1 p.2 ∂(qs (φ n))) := by
    have hh := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (f := fun p : X × X => dist p.1 p.2) (by fun_prop) (fun _ => dist_nonneg)
      (fun G hG => le_liminf_measure_open_of_tendsto hq hG)
    change (∫⁻ p, ENNReal.ofReal (dist p.1 p.2) ∂(q : Measure (X × X))) ≤
      atTop.liminf (fun n => ∫⁻ p, ENNReal.ofReal (dist p.1 p.2) ∂(qs (φ n))) at hh
    simpa only [← edist_dist] using hh
  apply (wassersteinOnePrimal_le_cost μ ν hcouple).trans (hlim.trans _)
  have hb := hφ.tendsto_atTop.eventually hC
  exact liminf_le_of_frequently_le
    (hb.mono (fun n hn => by simpa only [hcost] using hn)).frequently

/-- Primal transport distance is lower semicontinuous in the two weak marginals. -/
theorem lowerSemicontinuous_wassersteinOnePrimal
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] :
    LowerSemicontinuous (fun p : ProbabilityMeasure X × ProbabilityMeasure X =>
      wassersteinOnePrimal p.1 p.2) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro c
  apply isSeqClosed_iff_isClosed.mp
  intro ps p hp hconv
  exact wassersteinOnePrimal_le_of_tendsto ((continuous_fst.tendsto p).comp hconv)
    ((continuous_snd.tendsto p).comp hconv)
    (Eventually.of_forall hp)

/-- Weak convergence along any filter gives the transport liminf bound. -/
theorem wassersteinOnePrimal_le_liminf_of_tendsto
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    {ι : Type*} {l : Filter ι}
    {μs νs : ι → ProbabilityMeasure X} {μ ν : ProbabilityMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν)) :
    wassersteinOnePrimal μ ν ≤ l.liminf (fun i => wassersteinOnePrimal (μs i) (νs i)) := by
  apply le_of_forall_lt
  intro b hb
  obtain ⟨c, hbc, hc⟩ := exists_between hb
  apply hbc.trans_le
  apply le_liminf_of_le (by isBoundedDefault)
  exact ((hμ.prodMk_nhds hν).eventually
    (lowerSemicontinuous_wassersteinOnePrimal (μ, ν) c hc)).mono (fun _ h => h.le)

end MeasureTheory.ProbabilityMeasure

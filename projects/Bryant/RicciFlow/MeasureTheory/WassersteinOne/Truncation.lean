/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingMonotoneCost
import RicciFlow.MeasureTheory.Measure.CouplingOptimal
import RicciFlow.MeasureTheory.WassersteinOne.Primal

/-!
# Removing bounded distance truncations

Compactness produces one actual coupling from the separately feasible bounded
cost problems. The result does not assume finite first or second moments.
-/

open MeasureTheory Set
open scoped ENNReal
namespace MeasureTheory.ProbabilityMeasure
/-- If every bounded truncation of distance has a coupling of cost at most B, one actual
coupling has full distance cost at most B. -/
theorem exists_isCoupling_lintegral_edist_le_of_truncations
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    (μ ν : ProbabilityMeasure X) (B : ℝ≥0∞)
    (hex : ∀ n : ℕ, ∃ q : Measure (X × X),
      q.IsCoupling (μ : Measure X) (ν : Measure X) ∧
        (∫⁻ p, min (edist p.1 p.2) (n : ℝ≥0∞) ∂q) ≤ B) :
    ∃ q : Measure (X × X), q.IsCoupling (μ : Measure X) (ν : Measure X) ∧
      (∫⁻ p, edist p.1 p.2 ∂q) ≤ B := by
  obtain ⟨q,hq,hbound⟩ := exists_isCoupling_lintegral_iSup_le μ ν
    (fun n p => min (dist p.1 p.2) (n : ℝ))
    (fun _ => (continuous_fst.dist continuous_snd).min continuous_const)
    (fun _ _ => le_min dist_nonneg (by positivity))
    (fun p n m hnm => min_le_min_left _ (by exact_mod_cast hnm)) B (by
      intro n
      obtain ⟨q,hq,hb⟩ := hex n
      refine ⟨q,hq,?_⟩
      simpa only [ENNReal.ofReal_min,← edist_dist,ENNReal.ofReal_natCast] using hb)
  refine ⟨q,hq,?_⟩
  have heq (p : X × X) :
      (⨆ n : ℕ, ENNReal.ofReal (min (dist p.1 p.2) (n : ℝ))) = edist p.1 p.2 := by
    simp only [ENNReal.ofReal_min,← edist_dist,ENNReal.ofReal_natCast]
    rw [← inf_iSup_eq,ENNReal.iSup_natCast,inf_top_eq]
  simpa only [heq] using hbound
/-- Bounds supplied by possibly different couplings for all truncated distances bound the
full primal transport distance. -/
theorem wassersteinOnePrimal_le_of_truncated_couplings
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    (μ ν : ProbabilityMeasure X) (B : ℝ≥0∞)
    (hex : ∀ n : ℕ, ∃ q : Measure (X × X),
      q.IsCoupling (μ : Measure X) (ν : Measure X) ∧
        (∫⁻ p, min (edist p.1 p.2) (n : ℝ≥0∞) ∂q) ≤ B) :
    wassersteinOnePrimal μ ν ≤ B := by
  obtain ⟨q,hq,hb⟩ := exists_isCoupling_lintegral_edist_le_of_truncations μ ν B hex
  exact (wassersteinOnePrimal_le_cost μ ν hq).trans hb
end MeasureTheory.ProbabilityMeasure
namespace MeasureTheory.ProbabilityMeasure
/-- A primal transport bound is equivalent to feasibility of the same bound for every
natural-number truncation of distance. -/
theorem wassersteinOnePrimal_le_iff_truncated_couplings
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    (μ ν : ProbabilityMeasure X) (B : ℝ≥0∞) :
    wassersteinOnePrimal μ ν ≤ B ↔
    ∀ n : ℕ, ∃ q : Measure (X × X),
      q.IsCoupling (μ : Measure X) (ν : Measure X) ∧
        (∫⁻ p, min (edist p.1 p.2) (n : ℝ≥0∞) ∂q) ≤ B := by
  constructor
  · intro h n
    obtain ⟨q,hq,hcost⟩ := exists_isCoupling_min_lintegral μ ν
      (c := fun p => dist p.1 p.2) (by fun_prop) (fun _ => dist_nonneg)
    have hmin : (∫⁻ p, edist p.1 p.2 ∂q) ≤ wassersteinOnePrimal μ ν := by
      apply le_iInf
      intro q'
      apply le_iInf
      intro hq'
      simpa only [← edist_dist] using hcost q' hq'
    exact ⟨q,hq,(lintegral_mono (fun p => min_le_left _ _)).trans (hmin.trans h)⟩
  · exact wassersteinOnePrimal_le_of_truncated_couplings μ ν B
end MeasureTheory.ProbabilityMeasure

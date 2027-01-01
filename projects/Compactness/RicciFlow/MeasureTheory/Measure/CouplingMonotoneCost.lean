/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingCompactness
import RicciFlow.MeasureTheory.Measure.IntegralCost

/-! # A common coupling for increasing cost bounds -/
open MeasureTheory Set Filter Function TopologicalSpace
open scoped ENNReal Topology
namespace MeasureTheory.ProbabilityMeasure
/-- A common upper bound attainable separately for increasing continuous nonnegative costs
is attained by one coupling for their pointwise supremum. -/
theorem exists_isCoupling_lintegral_iSup_le
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [CompleteSpace X] [CompleteSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : ℕ → X × Y → ℝ) (hc : ∀ n, Continuous (c n)) (hc0 : ∀ n p, 0 ≤ c n p)
    (hmono : ∀ p, Monotone (fun n => c n p)) (B : ℝ≥0∞)
    (hex : ∀ n, ∃ q : Measure (X × Y),
      q.IsCoupling (μ : Measure X) (ν : Measure Y) ∧
        (∫⁻ p, ENNReal.ofReal (c n p) ∂q) ≤ B) :
    ∃ q : Measure (X × Y), q.IsCoupling (μ : Measure X) (ν : Measure Y) ∧
      (∫⁻ p, ⨆ n, ENNReal.ofReal (c n p) ∂q) ≤ B := by
  let S : ℕ → Set (ProbabilityMeasure (X × Y)) := fun n =>
    {q | (q : Measure (X × Y)).IsCoupling (μ : Measure X) (ν : Measure Y)} ∩
      {q | (∫⁻ p, ENNReal.ofReal (c n p) ∂(q : Measure (X × Y))) ≤ B}
  have hclosed (n) : IsClosed (S n) :=
    (isClosed_setOf_isCoupling μ ν).inter
      ((lowerSemicontinuous_lintegral_ofReal (hc n) (hc0 n)).isClosed_preimage B)
  have hnonempty (n) : (S n).Nonempty := by
    obtain ⟨q,hq,hb⟩ := hex n
    let : IsProbabilityMeasure q := hq.isProbabilityMeasure
    exact ⟨q.toProbabilityMeasure,hq,hb⟩
  have hdec (n) : S (n+1) ⊆ S n := by
    intro q hq
    refine ⟨hq.1,?_⟩
    exact (lintegral_mono (fun p => ENNReal.ofReal_le_ofReal
      (hmono p (Nat.le_succ n)))).trans hq.2
  have hcompact : IsCompact (S 0) :=
    (isCompact_setOf_isCoupling μ ν).inter_right
      ((lowerSemicontinuous_lintegral_ofReal (hc 0) (hc0 0)).isClosed_preimage B)
  obtain ⟨q,hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hdec hnonempty hcompact hclosed
  have hall : ∀ n, q ∈ S n := mem_iInter.mp hq
  refine ⟨q,(hall 0).1,?_⟩
  rw [lintegral_iSup]
  · exact iSup_le (fun n => (hall n).2)
  · intro n
    exact ENNReal.measurable_ofReal.comp (hc n).measurable
  · intro n m hnm p
    exact ENNReal.ofReal_le_ofReal (hmono p hnm)
end MeasureTheory.ProbabilityMeasure

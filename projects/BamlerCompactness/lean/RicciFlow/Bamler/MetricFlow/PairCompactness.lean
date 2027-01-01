/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairRebaseControlled
import RicciFlow.Bamler.MetricFlow.PairFullControlledSubsequence
import RicciFlow.Topology.MetricSpace.SequentialTotalBounded
import RicciFlow.Bamler.MetricFlow.PairCompactnessClosed
import RicciFlow.Bamler.MetricFlow.PairQuotientComplete
/-! # Journal Theorem 7.4: compactness of the exact controlled class -/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPairSpace
universe u
variable {I J : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
/-- The exact Definition7.1 class is totally bounded in the EXISTING
intrinsic extended metric, for a finite-volume interval bounded above and finite J.
Actual full representatives and original-distance comparisons are constructed. -/
theorem totallyBounded_compactnessClass
    (hI : OrdConnected I) (hbounded : BddAbove I) (hvol : volume I ≠ ∞)
    (hJ : J.Finite) (hr : 0 < r) (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a) :
    TotallyBounded (compactnessClass.{u} I J H V b r) := by
  classical
  apply EMetric.totallyBounded_of_sequence_close_pair
  intro p hp ε hε
  choose P hP hPeq using hp
  let A := if sSup I ∈ J then I else I \ {sSup I}
  have hR : ∀ n, ∃ (hAI : A ⊆ I) (hnull : volume (I \ A) = 0)
      (R : MetricFlowPair.{u} A),
      OrdConnected A ∧ BddAbove A ∧ J ⊆ A ∧ R.CompactnessBounds A H V b r ∧
      (P n).IsAEIsometricOn (R.enlargeAmbient hAI hnull) J := by
    intro n
    obtain ⟨B,hBI,hnull,R,hBA,hB,hboundedB,hJB,hR,hPR⟩ :=
      (hP n).exists_fully_controlled_representative hI hbounded
    change B = A at hBA
    subst B
    exact ⟨hBI,hnull,R,hB,hboundedB,hJB,hR,hPR⟩
  choose hAI hnull R hA hboundedA hJA hR hPR using hR
  obtain ⟨δ,_,hδ,hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hδpos : 0 < δ := ENNReal.ofReal_pos.mp hδ
  obtain ⟨κ,hκ,hclose⟩ := MetricFlowPair.exists_subseq_pairwise_fDistance_le_of_full_bounds
    (hA 0) (hboundedA 0) (ne_top_of_le_ne_top hvol (measure_mono (hAI 0)))
    hJ (hJA 0) hr hb R hR hδpos
  refine ⟨κ 0,κ 1,hκ (by omega),?_⟩
  have hdist (i j : ℕ) : edist (p i) (p j) = (P i).fDistance (P j) J := by
    rw [← hPeq i,← hPeq j]
    rfl
  rw [hdist, (hPR (κ 0)).fDistance_eq (hPR (κ 1))]
  exact ((MetricFlowPair.fDistance_enlargeAmbient_le (R (κ 0)) (R (κ 1))
    (hAI (κ 0)) (hnull (κ 0))).trans (hclose 0 1)).trans_lt hδε

/-- Full journal Theorem7.4: the exact controlled class is compact in the
EXISTING pair quotient and its canonical intrinsic extended metric, for a
finite-volume interval bounded above, finite J, positive scale and positive
profile. No new quotient, assumed limit, total boundedness or completion is used. -/
theorem isCompact_compactnessClass
    (hI : OrdConnected I) (hbounded : BddAbove I) (hvol : volume I ≠ ∞)
    (hJ : J.Finite) (hr : 0 < r) (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a) :
    IsCompact (compactnessClass.{u} I J H V b r) :=
  (totallyBounded_compactnessClass hI hbounded hvol hJ hr hb).isCompact_of_isClosed
    (isClosed_compactnessClass hI hbounded H V b r)
end Bamler.MetricFlowPairSpace

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCompactness
/-! # Bounded-interval compactness and actual subsequential limits -/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPairSpace
universe u
variable {I J : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
/-- Journal Theorem7.4 for an explicitly bounded real interval: the
original controlled class is compact for every finite retained set. -/
theorem isCompact_compactnessClass_of_bounded
    (hI : OrdConnected I) (hbounded : Bornology.IsBounded I)
    (hJ : J.Finite) (hr : 0 < r) (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a) :
    IsCompact (compactnessClass.{u} I J H V b r) :=
  isCompact_compactnessClass hI hbounded.bddAbove (hbounded.measure_lt_top.ne)
    hJ hr hb
end Bamler.MetricFlowPairSpace
namespace Bamler.MetricFlowPair
universe u
variable {I J : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
/-- Every sequence of original controlled representatives on a finite
interval has a strict subsequence and an ACTUAL controlled limiting pair,
with the original intrinsic distances converging to zero. -/
theorem exists_subseq_limit_of_compactnessBounds
    (hI : OrdConnected I) (hbounded : BddAbove I) (hvol : volume I ≠ ∞)
    (hJ : J.Finite) (hr : 0 < r) (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds J H V b r) :
    ∃ (κ : ℕ → ℕ) (Q : MetricFlowPair.{u} I), StrictMono κ ∧
      Q.CompactnessBounds J H V b r ∧
      Tendsto (fun n => (P (κ n)).fDistance Q J) atTop (𝓝 0) := by
  let p (n : ℕ) := MetricFlowPairSpace.ofPair (P n) (hP n).fully
  have hp (n : ℕ) : p n ∈ MetricFlowPairSpace.compactnessClass I J H V b r :=
    ⟨P n,hP n,rfl⟩
  obtain ⟨q,hq,κ,hκ,hlim⟩ := (MetricFlowPairSpace.isCompact_compactnessClass
    hI hbounded hvol hJ hr hb).isSeqCompact hp
  obtain ⟨Q,hQ,hQeq⟩ := hq
  refine ⟨κ,Q,hκ,hQ,?_⟩
  have h := tendsto_iff_edist_tendsto_0.mp hlim
  rw [← hQeq] at h
  exact h
end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair
universe u
variable {I J : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
/-- The same compactness hypotheses construct a strict subsequence, an
actual controlled limit pair and ONE source-universe correspondence with complete
separable slices, retaining all of J, realizing convergence of the original pairs. -/
theorem exists_subseq_convergesWithin_of_compactnessBounds
    (hI : OrdConnected I) (hbounded : BddAbove I) (hvol : volume I ≠ ∞)
    (hJ : J.Finite) (hr : 0 < r) (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds J H V b r) :
    ∃ (κ : ℕ → ℕ) (Q : MetricFlowPair.{u} I), StrictMono κ ∧
      Q.CompactnessBounds J H V b r ∧
      ∃ C : MetricFlow.Correspondence.{u, u}
        (fun o : Option ℕ => (sequenceFamily (fun n => P (κ n)) Q o).flow) I,
        (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
        C.IsFullyDefinedOn J ∧ ConvergesWithin (sequenceFamily (fun n => P (κ n)) Q) C J := by
  obtain ⟨κ,Q,hκ,hQ,hlim⟩ := exists_subseq_limit_of_compactnessBounds
    hI hbounded hvol hJ hr hb P hP
  exact ⟨κ,Q,hκ,hQ,exists_convergesWithin (fun n => P (κ n)) Q J
    (fun n => (hP (κ n)).fully) hQ.fully hlim⟩
end Bamler.MetricFlowPair

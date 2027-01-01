/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairMeanSelection
import RicciFlow.Bamler.MetricFlow.PairCompactMeanDistance
import RicciFlow.MeasureTheory.Measure.CompactContinuitySet
/-! # Arbitrarily small subsequences of fully controlled pairs -/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
universe u
variable {I J : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
/-- On a finite-volume interval bounded above, a sequence of fully defined
controlled pairs has, at every positive accuracy, a strict subsequence with ALL
pairwise intrinsic distances below that accuracy while retaining any finite J. -/
theorem exists_subseq_pairwise_fDistance_le_of_full_bounds
    (hI : OrdConnected I) (hbounded : BddAbove I) (hvol : volume I ≠ ∞)
    (hJ : J.Finite) (hJI : J ⊆ I) (hr : 0 < r) (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ i j,
      (P (κ i)).fDistance (P (κ j)) J ≤ ENNReal.ofReal ε := by
  obtain ⟨φ,hφ,D,hlim,_,_,hcount⟩ :=
    exists_subseq_tendsto_mean_of_compactnessBounds hI hbounded P hP
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨K,hK,hKI,hJK,hD,hsmall⟩ :=
    MeasureTheory.exists_compact_continuity_superset_finite hI.measurableSet hvol hJ hJI
      D hcount (pow_ne_zero 2 (ne_of_gt (ENNReal.ofReal_pos.mpr hhalf)))
  have hroot : volume (I \ K) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal (ε / 2) := by
    calc
      _ ≤ (ENNReal.ofReal (ε / 2) ^ 2) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow hsmall.le (by norm_num)
      _ = _ := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
  obtain ⟨ψ,hψ,hclose⟩ := exists_subseq_fDistance_le_of_compact_mean_continuity
    hI hbounded hr hb (fun n => P (φ n)) (fun n => hP (φ n)) hK hKI D hD
    (fun t => hlim ⟨t,hKI t.2⟩) hhalf
  refine ⟨φ ∘ ψ,hφ.comp hψ,fun i j => ?_⟩
  calc
    _ ≤ (P (φ (ψ i))).fDistance (P (φ (ψ j))) K := fDistance_mono_retained _ _ hJK
    _ ≤ volume (I \ K) ^ (1 / (2 : ℝ)) + ENNReal.ofReal (ε / 2) := hclose i j
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hroot le_rfl
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hhalf.le hhalf.le]; congr 1; ring
end Bamler.MetricFlowPair

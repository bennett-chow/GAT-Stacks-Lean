/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
/-! # Summably small comparisons from zero intrinsic distance
Choose actual comparisons at prescribed positive radii. Borel--Cantelli supplies
one null exceptional set retaining J and eventual good times for every remaining time.
-/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
universe u v
namespace Bamler.MetricFlowPair
variable {I J : Set ℝ} (P Q : MetricFlowPair.{u} I)
/-- Zero intrinsic distance supplies an actual comparison at every prescribed positive radius. -/
theorem exists_comparison_of_fDistance_eq_zero (h : fDistance P Q J = 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ C : BinaryCorrespondence.{u, u} P Q,
      Nonempty (C.AdmissibleComparison false true P.conjugate Q.conjugate J r) := by
  obtain ⟨C, s, ⟨B⟩, hs⟩ := (fDistance_lt_iff_comparison P Q J).mp
    (show fDistance P Q J < ENNReal.ofReal r by rw [h]; exact ENNReal.ofReal_pos.mpr hr)
  have hsr : s ≤ r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hs |>.le
  exact ⟨C, ⟨B.monoRadius hsr⟩⟩

/-- Choose one actual comparison at each prescribed positive radius in a sequence. -/
theorem exists_comparison_sequence_of_fDistance_eq_zero (h : fDistance P Q J = 0)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ C : ℕ → BinaryCorrespondence.{u, u} P Q,
      Nonempty (∀ n, (C n).AdmissibleComparison false true P.conjugate Q.conjugate J (r n)) := by
  choose C B using fun n => exists_comparison_of_fDistance_eq_zero P Q h (hr n)
  exact ⟨C, ⟨fun n => Classical.choice (B n)⟩⟩

/-- Summable squared comparison radii give one null exceptional set retaining J.
Every remaining time eventually avoids the original exceptional sets and is an
actual common time. -/
theorem exists_null_exceptional_of_summable_comparisons
    {r : ℕ → ℝ} (C : ℕ → BinaryCorrespondence.{u, v} P Q)
    (B : ∀ n, (C n).AdmissibleComparison false true P.conjugate Q.conjugate J (r n))
    (hr : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞) :
    ∃ E : Set ℝ, E ⊆ I ∧ volume E = 0 ∧ J ⊆ I \ E ∧
      I \ E ⊆ P.times ∩ Q.times ∧
      ∀ t ∈ I \ E, ∀ᶠ n in atTop, t ∈ I \ (B n).exceptional := by
  let E := limsup (fun n => (B n).exceptional) atTop
  have hsum : (∑' n, volume (B n).exceptional) ≠ ∞ :=
    ne_top_of_le_ne_top hr (ENNReal.tsum_le_tsum fun n => (B n).volume_le)
  have hnull : volume E = 0 := measure_limsup_atTop_eq_zero hsum
  have hEI : E ⊆ I := by
    intro t ht
    obtain ⟨n, hn⟩ := ((mem_limsup_iff_frequently_mem).mp ht).exists
    exact (B n).exceptional_subset hn
  have hev (t : ℝ) (ht : t ∈ I \ E) : ∀ᶠ n in atTop, t ∈ I \ (B n).exceptional := by
    have hn : ∀ᶠ n in atTop, t ∉ (B n).exceptional := by
      exact not_frequently.mp (fun hf => ht.2 ((mem_limsup_iff_frequently_mem).mpr hf))
    exact hn.mono fun _ hn => ⟨ht.1, hn⟩
  refine ⟨E, hEI, hnull, ?_, ?_, hev⟩
  · intro t ht
    refine ⟨((B 0).retained ht).1, ?_⟩
    intro hE
    obtain ⟨n, hn⟩ := ((mem_limsup_iff_frequently_mem).mp hE).exists
    exact ((B n).retained ht).2 hn
  · intro t ht
    obtain ⟨n, hn⟩ := (hev t ht).exists
    exact ⟨(C n).subset_domain false ((B n).defined hn).1,
      (C n).subset_domain true ((B n).defined hn).2⟩
end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair
variable {I J : Set ℝ} (P Q : MetricFlowPair.{u} I)

/-- Zero intrinsic distance supplies actual comparisons at geometric radii and one common
conull domain retaining J. Their original coupling families remain available eventually. -/
theorem exists_geometric_comparisons_of_fDistance_eq_zero (h : fDistance P Q J = 0) :
    ∃ (C : ℕ → BinaryCorrespondence.{u, u} P Q)
      (B : ∀ n, (C n).AdmissibleComparison false true P.conjugate Q.conjugate J
        ((1 / 2 : ℝ) ^ n)) (E : Set ℝ),
      E ⊆ I ∧ volume E = 0 ∧ J ⊆ I \ E ∧ I \ E ⊆ P.times ∩ Q.times ∧
      ∀ t ∈ I \ E, ∀ᶠ n in atTop, t ∈ I \ (B n).exceptional := by
  obtain ⟨C, ⟨B⟩⟩ := exists_comparison_sequence_of_fDistance_eq_zero P Q h
    (fun n => (1 / 2 : ℝ) ^ n) (fun _ => pow_pos (by norm_num) _)
  have hs : (∑' n, ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ 2)) ≠ ∞ := by
    simp_rw [pow_right_comm (1 / 2 : ℝ) _ 2, ENNReal.ofReal_pow (sq_nonneg _)]
    exact (tsum_geometric_lt_top.mpr (by norm_num)).ne
  obtain ⟨E, hE⟩ := exists_null_exceptional_of_summable_comparisons P Q C B hs
  exact ⟨C, B, E, hE⟩
end Bamler.MetricFlowPair

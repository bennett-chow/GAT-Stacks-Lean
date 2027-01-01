/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCauchySubsequence
import RicciFlow.Bamler.MetricFlow.PairSummableLimit
import RicciFlow.Bamler.MetricFlow.PairIntrinsicTriangle
/-! # Actual limits of entire intrinsic Cauchy sequences -/
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
open Filter
open scoped ENNReal Topology
universe u

/-- Every intrinsic Cauchy sequence of actual metric flow pairs has an actual
limit pair retaining J, and the ENTIRE sequence converges intrinsically to it.
Construct a fast subsequence, actual comparisons and their complete gluing,
apply the proved within-limit theorem, then recover the entire sequence by the
intrinsic triangle inequality. No limit, common domain or ambient family is
assumed. The stronger arbitrary ambient-time-set form specializes to intervals. -/
theorem exists_limit_of_cauchy {A J : Set ℝ} (P : ℕ → MetricFlowPair.{u} A)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      fDistance (P i) (P j) J ≤ ENNReal.ofReal ε) :
    ∃ Q : MetricFlowPair.{u} A, Q.IsFullyDefinedOn J ∧
      Tendsto (fun n => fDistance (P n) Q J) atTop (𝓝 0) := by
  classical
  let r (n : ℕ) : ℝ := (1 / 2) ^ n
  have hpos (n : ℕ) : 0 < r n := pow_pos (by norm_num) n
  have hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞ := by
    simp only [r, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (tsum_geometric_lt_top.mpr (by norm_num)).ne
  obtain ⟨φ, hφ, C, ⟨B⟩⟩ := exists_subsequence_comparisons_of_cauchy P hc r hpos
  obtain ⟨Q, hQ, hsub⟩ := exists_limit_of_summable_adjacent_comparisons (P ∘ φ) C B hr
  refine ⟨Q, hQ, ?_⟩
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨a, _, ha', haε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have ha : 0 < a := ENNReal.ofReal_pos.mp ha'
  obtain ⟨N, hN⟩ := hc (a / 2) (half_pos ha)
  obtain ⟨k, hk, hkφ⟩ := ((hsub.eventually_lt_const
    (ENNReal.ofReal_pos.mpr (half_pos ha))).and
      (hφ.tendsto_atTop.eventually (eventually_ge_atTop N))).exists
  filter_upwards [eventually_ge_atTop N] with n hn
  calc
    _ ≤ fDistance (P n) (P (φ k)) J +
        fDistance (P (φ k)) Q J := fDistance_triangle _ _ _ J
    _ ≤ ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) := add_le_add (hN n hn (φ k) hkφ) hk.le
    _ = ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ ε := haε.le
end Bamler.MetricFlowPair

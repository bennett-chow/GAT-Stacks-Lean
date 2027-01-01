/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceSummableLimit
import RicciFlow.Bamler.MetricFlow.CorrespondenceAdjoinReindex
/-! # Actual same-ambient limit of the whole Cauchy sequence -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v w
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A J : Set ℝ}
/-- A within-Cauchy sequence in complete separable ambient slices has an actual
conull full-support limit retaining J in the SAME ambient slices. Its adjoined
within-distance tends to zero along the ENTIRE original sequence. Construct a
fast subsequence, then use the actual within-triangle and original Cauchy bound.
No common actual time domain, moment bound or limiting object is assumed. -/
theorem exists_conull_limit_within_of_cauchy_separable
    {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A J : Set ℝ}
    (C : Correspondence.{u, u} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)] [∀ t : A, SeparableSpace (C.Space t)]
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      C.fDistanceWithin i j (μ i) (μ j) J ≤ ENNReal.ofReal ε) :
    ∃ (L : Set ℝ) (hLA : L ⊆ A), J ⊆ L ∧ volume (A \ L) = 0 ∧
      ∃ (G : MetricFlow.{u} L) (ν : G.ConjugateHeatFlow)
      (e : ∀ t, G.Slice t → C.Space ⟨t, hLA t.property⟩) (he : ∀ t, Isometry (e t)),
      (∀ t, (ν.probability t : Measure (G.Slice t)).support = univ) ∧
      Tendsto (fun n => (C.adjoinFlow hLA G e he).fDistanceWithin (some n) none (μ n) ν J)
        atTop (𝓝 0) := by
  classical
  let r (n : ℕ) : ℝ := (1 / 2) ^ n
  have hpos (n : ℕ) : 0 < r n := pow_pos (by norm_num) n
  have hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞ := by
    simp only [r, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (tsum_geometric_lt_top.mpr (by norm_num)).ne
  have hr2 : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞ := by
    have he (n : ℕ) : r n ^ 2 = (1 / 4 : ℝ) ^ n := by
      dsimp [r]
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      congr 1
      norm_num
    simp only [he, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact (tsum_geometric_lt_top.mpr (by norm_num)).ne
  obtain ⟨φ, hφ, ⟨B⟩⟩ := C.exists_subsequence_comparisons_of_cauchy μ hc r hpos
  let Cφ := C.reindex φ
  let : ∀ t : A, CompleteSpace (Cφ.Space t) :=
    fun t => inferInstanceAs (CompleteSpace (C.Space t))
  let : ∀ t : A, SeparableSpace (Cφ.Space t) :=
    fun t => inferInstanceAs (SeparableSpace (C.Space t))
  obtain ⟨L, hLA, hJL, hnull, G, ν, e, he, hfull, hlim⟩ :=
    Cφ.exists_conull_limit_within_of_summable_comparisons (fun n => μ (φ n)) B hr hr2
  refine ⟨L, hLA, hJL, hnull, G, ν, e, he, hfull, ?_⟩
  let D := C.adjoinFlow hLA G e he
  have hsub : Tendsto (fun n => D.fDistanceWithin (some (φ n)) none (μ (φ n)) ν J)
      atTop (𝓝 0) :=
    hlim.congr fun n => C.fDistanceWithin_adjoinFlow_reindex φ hLA G e he n (μ (φ n)) ν
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨a, _, ha', haε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have ha : 0 < a := ENNReal.ofReal_pos.mp ha'
  obtain ⟨N, hN⟩ := hc (a / 2) (half_pos ha)
  obtain ⟨k, hk, hkφ⟩ := ((hsub.eventually_lt_const
    (ENNReal.ofReal_pos.mpr (half_pos ha))).and
      (hφ.tendsto_atTop.eventually (eventually_ge_atTop N))).exists
  filter_upwards [eventually_ge_atTop N] with n hn
  have hold : D.fDistanceWithin (some n) (some (φ k)) (μ n) (μ (φ k)) J ≤
      ENNReal.ofReal (a / 2) :=
    (D.fDistanceWithin_reindex Option.some).symm.trans_le (hN n hn (φ k) hkφ)
  calc
    _ ≤ D.fDistanceWithin (some n) (some (φ k)) (μ n) (μ (φ k)) J +
        D.fDistanceWithin (some (φ k)) none (μ (φ k)) ν J := D.fDistanceWithin_triangle
    _ ≤ ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) := add_le_add hold hk.le
    _ = ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ ε := haε.le
end Bamler.MetricFlow.Correspondence

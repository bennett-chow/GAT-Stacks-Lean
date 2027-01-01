/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairDiagonalCauchy
import RicciFlow.Bamler.MetricFlow.PairCompactMeanDistance
/-! # Controlled diagonal subsequences from conull continuity exhaustions -/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
universe u
/-- For actual fully controlled pairs with pointwise mean limit D, increasing
compact continuity sets with vanishing complement volumes give ONE subsequence
intrinsically Cauchy at every stage. Exact all-time coverage is unnecessary. -/
theorem exists_subsequence_cauchy_of_compact_continuity_exhaustion
    {I : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : OrdConnected I) (hbounded : BddAbove I) (hr : 0 < r)
    (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r)
    (D : I → ℝ)
    (hlim : ∀ t : I, Tendsto (fun n => (P n).conjugate.meanDistance
      ⟨t, (hP n).fully t.2⟩) atTop (𝓝 (D t)))
    (K : ℕ → Set ℝ) (hKmono : Monotone K)
    (hK : ∀ n, IsCompact (K n) ∧ K n ⊆ I ∧ ContinuousOn D {t | (t : ℝ) ∈ K n})
    (hvol : Tendsto (fun n => volume (I \ K n)) atTop (𝓝 0)) :
    ∃ δ : ℕ → ℕ, StrictMono δ ∧ ∀ k, ∀ ε : ℝ, 0 < ε →
      ∃ N, ∀ i ≥ N, ∀ j ≥ N,
        fDistance (P (δ i)) (P (δ j)) (K k) ≤ ENNReal.ofReal ε := by
  let e (n : ℕ) := volume (I \ K n) ^ (1 / (2 : ℝ)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ n)
  have he : Tendsto e atTop (𝓝 0) := by
    have hroot := hvol.ennrpow_const (1 / (2 : ℝ))
    have hpow := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
    simpa only [e, Function.comp_apply, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ENNReal.ofReal_zero, zero_add] using hroot.add hpow
  apply exists_subsequence_increasing_cauchy_of_pairwise_extraction P K hKmono e he
  intro k φ hφ
  exact exists_subseq_fDistance_le_of_compact_mean_continuity hI hbounded hr hb
    (P ∘ φ) (fun n => hP (φ n)) (hK k).1 (hK k).2.1 D (hK k).2.2
    (fun t => (hlim ⟨t, (hK k).2.1 t.2⟩).comp hφ.tendsto_atTop)
    (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k)
end Bamler.MetricFlowPair

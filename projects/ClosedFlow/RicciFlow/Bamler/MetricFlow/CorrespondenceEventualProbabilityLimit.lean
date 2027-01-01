/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceRetainedSliceBound
import RicciFlow.Bamler.MetricFlow.ComparisonReindex
import RicciFlow.MeasureTheory.WassersteinOne.CauchyConvergence
/-! # Distinguished probability limits at eventually embedded times -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A J : Set ℝ}

/-- Within-correspondence Cauchy control is preserved by any cofinal reindexing. -/
theorem fDistanceWithin_cauchy_reindex_of_tendsto
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      C.fDistanceWithin i j (μ i) (μ j) J ≤ ENNReal.ofReal ε)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      (C.reindex φ).fDistanceWithin i j (μ (φ i)) (μ (φ j)) J ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := hc ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hφ.eventually (eventually_ge_atTop N))
  refine ⟨M, fun i hi j hj => ?_⟩
  exact (fDistanceWithin_reindex φ).trans_le (hN (φ i) (hM i hi) (φ j) (hM j hj))

/-- Construct one actual distinguished probability limit at an eventually embedded
retained time. Every valid offset tail converges to this same probability,
both weakly and in extended transport. -/
theorem exists_probability_limit_of_eventually_embedded
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    (t : A) [CompleteSpace (C.Space t)] [SeparableSpace (C.Space t)]
    (ht : ∀ᶠ n in atTop, (t : ℝ) ∈ C.times n) (htJ : (t : ℝ) ∈ J)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      C.fDistanceWithin i j (μ i) (μ j) J ≤ ENNReal.ofReal ε) :
    ∃ σ : ProbabilityMeasure (C.Space t),
      ∀ (N : ℕ) (hN : ∀ n, (t : ℝ) ∈ C.times (n + N)),
        Tendsto (fun n => ((μ (n + N)).probability
          ⟨t, C.subset_domain (n + N) (hN n)⟩).map
            (C.embedding (n + N) ⟨t, hN n⟩)) atTop (𝓝 σ) ∧
        Tendsto (fun n => wassersteinOnePrimal
          (((μ (n + N)).probability ⟨t, C.subset_domain (n + N) (hN n)⟩).map
            (C.embedding (n + N) ⟨t, hN n⟩)) σ) atTop (𝓝 0) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ht
  have h₀ (n : ℕ) : (t : ℝ) ∈ C.times (n + N₀) :=
    hN₀ _ (Nat.le_add_left N₀ n)
  let p (n : ℕ) : ProbabilityMeasure (C.Space t) := ((μ (n + N₀)).probability
    ⟨t, C.subset_domain (n + N₀) (h₀ n)⟩).map (C.embedding (n + N₀) ⟨t, h₀ n⟩)
  have hcp : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      wassersteinOnePrimal (p m) (p n) < ε := by
    intro ε hε
    obtain ⟨η, hη, hηε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    have hηR : 0 < (η : ℝ) := by exact_mod_cast hη
    obtain ⟨N, hN⟩ := hc η hηR
    refine ⟨N, fun m hm n hn => ?_⟩
    have hlow := C.wassersteinOnePrimal_le_fDistanceWithin_of_retained
      (m + N₀) (n + N₀) (μ (m + N₀)) (μ (n + N₀)) ⟨t, h₀ m, h₀ n⟩ htJ
    exact (hlow.trans (hN _ (by omega) _ (by omega))).trans_lt (by simpa using hηε)
  obtain ⟨σ, hweak, hW⟩ := exists_tendsto_wassersteinOnePrimal_of_cauchy (X := C.Space t) p hcp
  have he (a b : ℕ) (ha : (t : ℝ) ∈ C.times a) (hb : (t : ℝ) ∈ C.times b) (hab : a = b) :
      ((μ a).probability ⟨t, C.subset_domain a ha⟩).map (C.embedding a ⟨t, ha⟩) =
      ((μ b).probability ⟨t, C.subset_domain b hb⟩).map (C.embedding b ⟨t, hb⟩) := by
    subst b
    rfl
  refine ⟨σ, fun N hN => ⟨?_, ?_⟩⟩
  · apply (tendsto_add_atTop_iff_nat N₀).mp
    exact (hweak.comp (tendsto_add_atTop_nat N)).congr
      (fun n => he _ _ _ _ (by dsimp; omega))
  · apply (tendsto_add_atTop_iff_nat N₀).mp
    exact (hW.comp (tendsto_add_atTop_nat N)).congr
      (fun n => congrArg (fun q => wassersteinOnePrimal q σ) (he _ _ _ _ (by dsimp; omega)))
end Bamler.MetricFlow.Correspondence

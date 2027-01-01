/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceCauchyTails
/-! # Conull eventual domains from actual summable consecutive comparisons -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A J : Set ℝ}
/-- Actual consecutive comparisons with summable radii and squared radii produce
a conull time set retaining J. Every surviving time is eventually embedded,
and the original within-distance is Cauchy retaining any two surviving times. -/
theorem exists_conull_eventual_cauchy_domain
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    {r : ℕ → ℝ}
    (B : ∀ n, C.AdmissibleComparison n (n + 1) (μ n) (μ (n + 1)) J (r n))
    (hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞)
    (hr2 : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞) :
    ∃ L : Set ℝ, L ⊆ A ∧ J ⊆ L ∧ volume (A \ L) = 0 ∧
      (∀ t ∈ L, ∀ᶠ n in atTop, t ∈ C.times n) ∧
      ∀ s ∈ L, ∀ t ∈ L, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
        C.fDistanceWithin i j (μ i) (μ j) ({s, t} : Set ℝ) ≤ ENNReal.ofReal ε := by
  obtain ⟨E, hEA, hE, hJ, hgood⟩ :=
    C.exists_null_exceptional_of_summable_successive_comparisons μ B hr2
  refine ⟨A \ E, sdiff_subset, hJ, ?_, ?_, ?_⟩
  · exact measure_mono_null (by intro t ht; by_contra hn; exact ht.2 ⟨ht.1, hn⟩) hE
  · intro t ht
    exact (hgood t ht).mono fun n hn => ((B n).defined hn).1
  · intro s hs t ht
    apply C.fDistanceWithin_cauchy_of_good_tail μ B hr
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hgood s hs).and (hgood t ht))
    refine ⟨N, ?_⟩
    intro x hx
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hx :
      x = s ∨ x = t) with hxs | hxt
    · subst x
      refine ⟨hs.1, ?_⟩
      intro hbad
      obtain ⟨k, hk⟩ := mem_iUnion.mp hbad
      obtain ⟨hNk, hsk⟩ := mem_iUnion.mp hk
      exact (hN k hNk).1.2 hsk
    · subst x
      refine ⟨ht.1, ?_⟩
      intro hbad
      obtain ⟨k, hk⟩ := mem_iUnion.mp hbad
      obtain ⟨hNk, htk⟩ := mem_iUnion.mp hk
      exact (hN k hNk).2.2 htk
end Bamler.MetricFlow.Correspondence

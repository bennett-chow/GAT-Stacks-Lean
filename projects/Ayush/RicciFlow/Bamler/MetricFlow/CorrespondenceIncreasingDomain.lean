/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceConullLimitFlow
import RicciFlow.Bamler.MetricFlow.ComparisonRetainGoodTimes
/-! # Actual conull limit flows retaining an increasing union of time sets -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
/-- Actual consecutive comparisons retaining increasing sets J_n, with
summable radii and squared radii, give a conull common eventual domain
containing their ENTIRE union and Cauchy control retaining any two surviving times. -/
theorem exists_conull_eventual_cauchy_domain_increasing
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    (J : ℕ → Set ℝ) (hJ : Monotone J)
    {r : ℕ → ℝ}
    (B : ∀ n, C.AdmissibleComparison n (n + 1) (μ n) (μ (n + 1)) (J n) (r n))
    (hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞)
    (hr2 : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞) :
    ∃ L : Set ℝ, L ⊆ A ∧ (⋃ n, J n) ⊆ L ∧ volume (A \ L) = 0 ∧
      (∀ t ∈ L, ∀ᶠ n in atTop, t ∈ C.times n) ∧
      ∀ s ∈ L, ∀ t ∈ L, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
        C.fDistanceWithin i j (μ i) (μ j) ({s, t} : Set ℝ) ≤ ENNReal.ofReal ε := by
  let E := limsup (fun n => (B n).exceptional) atTop
  have hsum : (∑' n, volume (B n).exceptional) ≠ ∞ :=
    ne_top_of_le_ne_top hr2 (ENNReal.tsum_le_tsum fun n => (B n).volume_le)
  have hE : volume E = 0 := measure_limsup_atTop_eq_zero hsum
  have hret : (⋃ n, J n) ⊆ A \ E := by
    intro t ht
    obtain ⟨k,hk⟩ := mem_iUnion.mp ht
    refine ⟨((B k).retained hk).1,?_⟩
    intro htE
    have hev : ∀ᶠ n in atTop, t ∉ (B n).exceptional :=
      (eventually_ge_atTop k).mono fun n hn => ((B n).retained (hJ hn hk)).2
    exact (not_frequently.mpr hev) ((mem_limsup_iff_frequently_mem).mp htE)
  have hgood : ∀ t ∈ A \ E, ∀ᶠ n in atTop, t ∈ A \ (B n).exceptional := by
    intro t ht
    have hn : ∀ᶠ n in atTop, t ∉ (B n).exceptional :=
      not_frequently.mp (fun hf => ht.2 ((mem_limsup_iff_frequently_mem).mpr hf))
    exact hn.mono fun _ hn => ⟨ht.1,hn⟩
  let B' (n : ℕ) := (B n).monoRetained (empty_subset (J n))
  refine ⟨A \ E, sdiff_subset, hret, ?_, ?_, ?_⟩
  · exact measure_mono_null (by intro t ht; by_contra hn; exact ht.2 ⟨ht.1, hn⟩) hE
  · intro t ht
    exact (hgood t ht).mono fun n hn => ((B n).defined hn).1
  · intro s hs t ht
    apply C.fDistanceWithin_cauchy_of_good_tail μ B' hr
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

namespace Bamler.MetricFlow.Correspondence
universe u v
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
/-- Construct an ACTUAL full-support limit metric flow containing the union
of increasing retained sets, in the SAME complete separable ambient slices.
Distinguished probabilities and every ordered backward row converge along
every valid tail; all metric-flow laws are derived. -/
theorem exists_conull_limit_flow_of_increasing_summable_comparisons
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)] [∀ t : A, SeparableSpace (C.Space t)]
    (J : ℕ → Set ℝ) (hJ : Monotone J)
    {r : ℕ → ℝ}
    (B : ∀ n, C.AdmissibleComparison n (n + 1) (μ n) (μ (n + 1)) (J n) (r n))
    (hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞)
    (hr2 : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞) :
    ∃ (L : Set ℝ) (hLA : L ⊆ A), (⋃ n, J n) ⊆ L ∧ volume (A \ L) = 0 ∧
      (∀ t ∈ L, ∀ᶠ n in atTop, t ∈ C.times n) ∧
      ∃ (G : MetricFlow.{v} L) (ν : G.ConjugateHeatFlow)
      (e : ∀ t, G.Slice t → C.Space ⟨t, hLA t.property⟩),
      (∀ t, Isometry (e t)) ∧
      (∀ t, (ν.probability t : Measure (G.Slice t)).support = univ) ∧
      (∀ (t : L) (N : ℕ) (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)),
        Tendsto (fun n => wassersteinOnePrimal
          (((μ (n + N)).probability ⟨t, C.subset_domain (n + N) (htN n)⟩).map
            (C.embedding (n + N) ⟨t, htN n⟩)) ((ν.probability t).map (e t))) atTop (𝓝 0)) ∧
      ∀ (s t : L) (hst : s ≤ t) (N : ℕ)
        (hsN : ∀ n, (s : ℝ) ∈ C.times (n + N))
        (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)) (x : G.Slice t)
        (xn : ∀ n, (F (n + N)).Slice ⟨t, C.subset_domain (n + N) (htN n)⟩),
        Tendsto (fun n => C.embedding (n + N) ⟨t, htN n⟩ (xn n)) atTop (𝓝 (e t x)) →
        Tendsto (fun n => wassersteinOnePrimal
          (((F (n + N)).kernelProbability ⟨s, C.subset_domain (n + N) (hsN n)⟩
            ⟨t, C.subset_domain (n + N) (htN n)⟩ hst (xn n)).map
              (C.embedding (n + N) ⟨s, hsN n⟩))
          ((G.kernelProbability s t hst x).map (e s))) atTop (𝓝 0) := by
  obtain ⟨L, hLA, hJL, hnull, ht, hc⟩ :=
    C.exists_conull_eventual_cauchy_domain_increasing μ J hJ B hr hr2
  let D := C.restrictTime hLA
  let : ∀ t : L, CompleteSpace (D.Space t) :=
    fun t => inferInstanceAs (CompleteSpace (C.Space ⟨t, hLA t.property⟩))
  let : ∀ t : L, SeparableSpace (D.Space t) :=
    fun t => inferInstanceAs (SeparableSpace (C.Space ⟨t, hLA t.property⟩))
  have htimes (t : L) : ∀ᶠ n in atTop, (t : ℝ) ∈ D.times n :=
    (ht t t.property).mono fun _ hn => ⟨hn, t.property⟩
  have hcD (s t : L) : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      D.fDistanceWithin i j (μ i) (μ j) ({(s : ℝ), (t : ℝ)} : Set ℝ) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hc s s.property t t.property ε hε
    refine ⟨N, fun i hi j hj => ?_⟩
    have hpair : ({(s : ℝ), (t : ℝ)} : Set ℝ) ⊆ L := by
      intro x hx
      rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hx :
        x = (s : ℝ) ∨ x = (t : ℝ)) with hs | ht
      · exact hs ▸ s.property
      · exact ht ▸ t.property
    exact (fDistanceWithin_restrictConullTime_le (C := C) hLA hpair hnull).trans (hN i hi j hj)
  obtain ⟨G, ν, e, he, hfull, hp, hk⟩ :=
    D.exists_limit_flow_of_cauchy_at_eventually_embedded_times μ htimes hcD
  refine ⟨L, hLA, hJL, hnull, ht, G, ν, e, he, hfull, ?_, ?_⟩
  · intro t N htN
    exact hp t N (fun n => ⟨htN n, t.property⟩)
  · intro s t hst N hsN htN x xn hxn
    exact hk s t hst N (fun n => ⟨hsN n, s.property⟩)
      (fun n => ⟨htN n, t.property⟩) x xn hxn
end Bamler.MetricFlow.Correspondence

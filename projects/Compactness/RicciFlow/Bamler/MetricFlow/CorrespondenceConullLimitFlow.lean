/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceEventualLimitFlow
import RicciFlow.Bamler.MetricFlow.CorrespondenceConullRestriction
import RicciFlow.Bamler.MetricFlow.CorrespondenceGoodTimeDomain
/-! # Actual conull limit metric flows retaining the designated times -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A J : Set ℝ}
/-- Construct an ACTUAL limit metric flow on a conull time domain retaining J from
actual consecutive comparisons with summable radii and squared radii. Its
full-support conjugate probability flow and every backward row converge along
every valid tail inside the SAME original ambient slices. No limiting flow,
probabilities, kernels or laws are assumed. This is the conull-flow construction
for journal5.19; within-correspondence convergence remains a separate assertion. -/
theorem exists_conull_limit_flow_of_summable_comparisons
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)] [∀ t : A, SeparableSpace (C.Space t)]
    {r : ℕ → ℝ}
    (B : ∀ n, C.AdmissibleComparison n (n + 1) (μ n) (μ (n + 1)) J (r n))
    (hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞)
    (hr2 : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞) :
    ∃ (L : Set ℝ) (hLA : L ⊆ A), J ⊆ L ∧ volume (A \ L) = 0 ∧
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
  obtain ⟨L, hLA, hJL, hnull, ht, hc⟩ := C.exists_conull_eventual_cauchy_domain μ B hr hr2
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

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairKernelGraphLimits
import RicciFlow.MeasureTheory.Measure.CouplingCluster
import RicciFlow.Bamler.MetricFlow.FlowIsometry
/-! # One flow isometry from vanishing actual comparisons
A compact product supplies all limiting couplings before pairwise subsequences
are selected. Their graph isometries preserve every ordered backward kernel.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlowPair
variable {I J : Set ℝ}

/-- Actual comparisons with radii tending to zero determine one flow isometry
on every common domain of eventually good times. The same slice maps preserve
the distinguished probabilities and every backward kernel; no interval assumption is needed. -/
theorem exists_flow_isometry_of_vanishing_comparisons
    (P Q : MetricFlowPair.{u} I) {r : ℕ → ℝ}
    (C : ℕ → BinaryCorrespondence.{u, v} P Q)
    (B : ∀ n, (C n).AdmissibleComparison false true P.conjugate Q.conjugate J (r n))
    (hr : Tendsto (fun n => ENNReal.ofReal (r n)) atTop (𝓝 0))
    (G : Set ℝ) (hG : G ⊆ P.times ∩ Q.times)
    (hgood : ∀ t ∈ G, ∀ᶠ n in atTop, t ∈ I \ (B n).exceptional) :
    ∃ f : MetricFlow.FlowIsometry (P.flow.restrict (hG.trans inter_subset_left))
      (Q.flow.restrict (hG.trans inter_subset_right)),
      ∀ t : G, (P.conjugate.probability ⟨t, (hG t.2).1⟩).map (f.slice t) =
        Q.conjugate.probability ⟨t, (hG t.2).2⟩ := by
  classical
  let X (t : G) := P.flow.Slice ⟨t, (hG t.2).1⟩
  let Y (t : G) := Q.flow.Slice ⟨t, (hG t.2).2⟩
  let μ (t : G) : ProbabilityMeasure (X t) := P.conjugate.probability ⟨t, (hG t.2).1⟩
  let ν (t : G) : ProbabilityMeasure (Y t) := Q.conjugate.probability ⟨t, (hG t.2).2⟩
  let qs (n : ℕ) (t : G) : ProbabilityMeasure (X t × Y t) :=
    if h : (t : ℝ) ∈ I \ (B n).exceptional then
      (B n).couplingProbability ⟨t, h⟩ else (μ t).prod (ν t)
  have hident (n : ℕ) (t : G) (ht : (t : ℝ) ∈ I \ (B n).exceptional) :
      qs n t = (B n).couplingProbability ⟨t, ht⟩ := dite_eq_left ht
  have hqs (n : ℕ) (t : G) : (qs n t : Measure (X t × Y t)).IsCoupling (μ t) (ν t) := by
    by_cases h : (t : ℝ) ∈ I \ (B n).exceptional
    · exact (congrArg (fun q : ProbabilityMeasure (X t × Y t) =>
        (q : Measure (X t × Y t)).IsCoupling (μ t) (ν t)) (hident n t h)).mpr
          ((B n).isCoupling _)
    · have heq : qs n t = (μ t).prod (ν t) := dite_eq_right h
      exact (congrArg (fun q : ProbabilityMeasure (X t × Y t) =>
        (q : Measure (X t × Y t)).IsCoupling (μ t) (ν t)) heq).mpr
          (Measure.isCoupling_prod _ _)
  obtain ⟨q, hq, hpair⟩ := exists_simultaneous_coupling_pair_limits μ ν qs hqs
  have htail (s t : G) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ N : ℕ, ∀ n, (s : ℝ) ∈ I \ (B (φ (n + N))).exceptional ∧
        (t : ℝ) ∈ I \ (B (φ (n + N))).exceptional := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hφ.tendsto_atTop.eventually ((hgood s s.2).and (hgood t t.2)))
    exact ⟨N, fun n => hN (n + N) (Nat.le_add_left N n)⟩
  have he (t : G) : ∃ e : X t ≃ᵢ Y t,
      (μ t).map e = ν t ∧ q t = (μ t).map (fun x => (x, e x)) := by
    obtain ⟨φ, hφ, hlim, _⟩ := hpair t t
    obtain ⟨N, hN⟩ := htail t t φ hφ
    let ψ (n : ℕ) := φ (n + N)
    have ht (n : ℕ) : (t : ℝ) ∈ I \ (B (ψ n)).exceptional := (hN n).1
    let ws (n : ℕ) : ProbabilityMeasure (X t × Y t) :=
      (B (ψ n)).couplingProbability ⟨t, ht n⟩
    have hlim' : Tendsto ws
        atTop (𝓝 (q t)) := by
      apply (hlim.comp (tendsto_add_atTop_nat N)).congr'
      exact Eventually.of_forall fun n => hident (ψ n) t (ht n)
    let a (n : ℕ) := (C (ψ n)).embedding false ⟨t, ((B (ψ n)).defined (ht n)).1⟩
    let b (n : ℕ) := (C (ψ n)).embedding true ⟨t, ((B (ψ n)).defined (ht n)).2⟩
    have hcost : Tendsto (fun n => ∫⁻ p : X t × Y t, edist (a n p.1) (b n p.2)
        ∂(ws n : Measure (X t × Y t))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hr.comp (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N)))
        (fun _ => bot_le) (fun n => (B (ψ n)).coupling_cost_le ⟨t, ht n⟩)
    have hμ : (μ t : Measure (X t)).IsOpenPosMeasure :=
      (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (P.fullSupport _)
    have hν : (ν t : Measure (Y t)).IsOpenPosMeasure :=
      (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (Q.fullSupport _)
    exact exists_isometryEquiv_graph_of_coupling_tendsto_of_cost_tendsto_zero (μ t) (ν t)
      (fun n => (C (ψ n)).Space ⟨t, (ht n).1⟩) a b
      (fun n => (C (ψ n)).isometry_embedding false _)
      (fun n => (C (ψ n)).isometry_embedding true _)
      ws (hq t) hlim' hcost
  choose e hmap hgraph using he
  have hkernel (s t : G) (hst : s ≤ t) (x : X t) :
      (P.flow.kernel ⟨s, (hG s.2).1⟩ ⟨t, (hG t.2).1⟩ hst x).map (e s) =
        Q.flow.kernel ⟨s, (hG s.2).2⟩ ⟨t, (hG t.2).2⟩ hst (e t x) := by
    obtain ⟨φ, hφ, hls, hlt⟩ := hpair s t
    obtain ⟨N, hN⟩ := htail s t φ hφ
    let ψ (n : ℕ) := φ (n + N)
    have hs (n : ℕ) : (s : ℝ) ∈ I \ (B (ψ n)).exceptional := (hN n).1
    have ht (n : ℕ) : (t : ℝ) ∈ I \ (B (ψ n)).exceptional := (hN n).2
    have hls' : Tendsto (fun n => (B (ψ n)).couplingProbability ⟨s, hs n⟩)
        atTop (𝓝 ((μ s).map (fun x => (x, e s x)))) := by
      rw [← hgraph s]
      apply (hls.comp (tendsto_add_atTop_nat N)).congr'
      exact Eventually.of_forall fun n => hident (ψ n) s (hs n)
    have hlt' : Tendsto (fun n => (B (ψ n)).couplingProbability ⟨t, ht n⟩)
        atTop (𝓝 ((μ t).map (fun x => (x, e t x)))) := by
      rw [← hgraph t]
      apply (hlt.comp (tendsto_add_atTop_nat N)).congr'
      exact Eventually.of_forall fun n => hident (ψ n) t (ht n)
    exact map_kernel_eq_of_comparison_graph_limits P Q (fun n => C (ψ n)) (fun n => B (ψ n))
      ⟨s, hG s.2⟩ ⟨t, hG t.2⟩ hst hs ht (e s) (e t)
      (hr.comp (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N))) hls' hlt' x
  exact ⟨⟨e, hkernel⟩, hmap⟩
end Bamler.MetricFlowPair

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairComparisonLimits
/-! # Graph limits of comparisons in varying ambient time windows
Main's separation engine with each comparison in its own ambient time window.
Only coupling and kernel cost bounds at good times are used. -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlowPair
variable {I J : Set ℝ}

/-- Graph limits of actual comparison couplings at two retained times force the
corresponding isometries to commute with the backward kernel. The n-th comparison
lives in its own ambient time window `A n`, which may vary with n; no
exceptional-volume bound is used. -/
theorem map_kernel_eq_of_window_comparison_graph_limits
    (P Q : MetricFlowPair.{u} I) {r : ℕ → ℝ} (A : ℕ → Set ℝ)
    (C : ∀ n, MetricFlow.Correspondence.{u, v} (fun b => (binaryFamily P Q b).flow) (A n))
    (B : ∀ n, (C n).AdmissibleComparison false true P.conjugate Q.conjugate J (r n))
    (s t : (P.times ∩ Q.times : Set ℝ)) (hst : s ≤ t)
    (hs : ∀ n, (s : ℝ) ∈ A n \ (B n).exceptional)
    (ht : ∀ n, (t : ℝ) ∈ A n \ (B n).exceptional)
    (es : P.flow.Slice ⟨s, s.2.1⟩ ≃ᵢ Q.flow.Slice ⟨s, s.2.2⟩)
    (et : P.flow.Slice ⟨t, t.2.1⟩ ≃ᵢ Q.flow.Slice ⟨t, t.2.2⟩)
    (hr : Tendsto (fun n => ENNReal.ofReal (r n)) atTop (𝓝 0))
    (hqs : Tendsto (fun n => (B n).couplingProbability ⟨s, hs n⟩) atTop
      (𝓝 ((P.conjugate.probability ⟨s, s.2.1⟩).map (fun x => (x, es x)))))
    (hqt : Tendsto (fun n => (B n).couplingProbability ⟨t, ht n⟩) atTop
      (𝓝 ((P.conjugate.probability ⟨t, t.2.1⟩).map (fun x => (x, et x)))))
    (x : P.flow.Slice ⟨t, t.2.1⟩) :
    (P.flow.kernel ⟨s, s.2.1⟩ ⟨t, t.2.1⟩ hst x).map es =
      Q.flow.kernel ⟨s, s.2.2⟩ ⟨t, t.2.2⟩ hst (et x) := by
  let st (n : ℕ) : (A n \ (B n).exceptional : Set ℝ) := ⟨s, hs n⟩
  let tt (n : ℕ) : (A n \ (B n).exceptional : Set ℝ) := ⟨t, ht n⟩
  let qs (n : ℕ) : ProbabilityMeasure
      (P.flow.Slice ⟨s, s.2.1⟩ × Q.flow.Slice ⟨s, s.2.2⟩) :=
    (B n).couplingProbability (st n)
  let qt (n : ℕ) : ProbabilityMeasure
      (P.flow.Slice ⟨t, t.2.1⟩ × Q.flow.Slice ⟨t, t.2.2⟩) :=
    (B n).couplingProbability (tt n)
  let μs := P.conjugate.probability ⟨s, s.2.1⟩
  let μt := P.conjugate.probability ⟨t, t.2.1⟩
  have hμs : (μs : Measure (P.flow.Slice ⟨s, s.2.1⟩)).IsOpenPosMeasure :=
    (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (P.fullSupport ⟨s, s.2.1⟩)
  have hμt : (μt : Measure (P.flow.Slice ⟨t, t.2.1⟩)).IsOpenPosMeasure :=
    (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (P.fullSupport ⟨t, t.2.1⟩)
  let a (n : ℕ) := (C n).embedding false ⟨s, ((B n).defined (hs n)).1⟩
  let b (n : ℕ) := (C n).embedding true ⟨s, ((B n).defined (hs n)).2⟩
  have ha (n : ℕ) : Isometry (a n) := (C n).isometry_embedding false _
  have hb (n : ℕ) : Isometry (b n) := (C n).isometry_embedding true _
  have hscost : Tendsto (fun n => ∫⁻ p : P.flow.Slice ⟨s, s.2.1⟩ × Q.flow.Slice ⟨s, s.2.2⟩,
      edist (a n p.1) (b n p.2)
      ∂(qs n :
        Measure (P.flow.Slice ⟨s, s.2.1⟩ × Q.flow.Slice ⟨s, s.2.2⟩))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => bot_le) (fun n => (B n).coupling_cost_le (st n))
  have halign := tendsto_ambient_distance_of_graph_tendsto μs
    (fun n => (C n).Space ⟨s, (hs n).1⟩) a b ha hb
    qs es hqs hscost
  let cost (n : ℕ) := (C n).kernelTransportCost false true
    ((B n).commonTime (st n)) ((B n).commonTime (tt n)) hst
  have hcost : Tendsto (fun n => ∫⁻ p, cost n p
      ∂(qt n :
        Measure (P.flow.Slice ⟨t, t.2.1⟩ × Q.flow.Slice ⟨t, t.2.2⟩))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => bot_le) (fun n => (B n).kernel_cost_le (st n) (tt n) hst)
  have hx : x ∈ (μt : Measure (P.flow.Slice ⟨t, t.2.1⟩)).support := by
    rw [Measure.support_eq_univ]
    trivial
  have hp := Measure.mem_support_map_of_continuous (μt : Measure (P.flow.Slice ⟨t, t.2.1⟩))
    (continuous_id.prodMk et.continuous) hx
  have hpoint : Tendsto (fun n => cost n (x, et x)) atTop (𝓝 0) := by
    apply tendsto_zero_of_edist_bound_lintegral_tendsto_zero hqt (f := cost) (K := 2)
      (fun n => (C n).kernelTransportCost_le_add_edist false true
        ((B n).commonTime (st n)) ((B n).commonTime (tt n)) hst)
      (fun n => (C n).measurable_kernelTransportCost false true
        ((B n).commonTime (st n)) ((B n).commonTime (tt n)) hst) hcost hp
  have hmap := map_eq_of_pointwise_alignment_in_arbitrary_ambients
    (P.flow.kernelProbability ⟨s, s.2.1⟩ ⟨t, t.2.1⟩ hst x)
    (Q.flow.kernelProbability ⟨s, s.2.2⟩ ⟨t, t.2.2⟩ hst (et x))
    (fun n => (C n).Space ⟨s, (hs n).1⟩) a b ha hb es es.continuous.measurable
    halign hpoint
  exact congrArg (fun m : ProbabilityMeasure (Q.flow.Slice ⟨s, s.2.2⟩) =>
    (m : Measure (Q.flow.Slice ⟨s, s.2.2⟩))) hmap

/-- Actual comparisons with radii tending to zero determine one flow isometry on
every common domain of eventually good times. The n-th comparison lives in its own
ambient time window `A n`, which may vary with n; no exceptional-volume bound is
used. The slice maps preserve the distinguished probabilities and every backward
kernel; no interval assumption is needed. -/
theorem exists_flow_isometry_of_vanishing_window_comparisons
    (P Q : MetricFlowPair.{u} I) {r : ℕ → ℝ} (A : ℕ → Set ℝ)
    (C : ∀ n, MetricFlow.Correspondence.{u, v} (fun b => (binaryFamily P Q b).flow) (A n))
    (B : ∀ n, (C n).AdmissibleComparison false true P.conjugate Q.conjugate J (r n))
    (hr : Tendsto (fun n => ENNReal.ofReal (r n)) atTop (𝓝 0))
    (G : Set ℝ) (hG : G ⊆ P.times ∩ Q.times)
    (hgood : ∀ t ∈ G, ∀ᶠ n in atTop, t ∈ A n \ (B n).exceptional) :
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
    if h : (t : ℝ) ∈ A n \ (B n).exceptional then
      (B n).couplingProbability ⟨t, h⟩ else (μ t).prod (ν t)
  have hident (n : ℕ) (t : G) (ht : (t : ℝ) ∈ A n \ (B n).exceptional) :
      qs n t = (B n).couplingProbability ⟨t, ht⟩ := dite_eq_left ht
  have hqs (n : ℕ) (t : G) : (qs n t : Measure (X t × Y t)).IsCoupling (μ t) (ν t) := by
    by_cases h : (t : ℝ) ∈ A n \ (B n).exceptional
    · exact (congrArg (fun q : ProbabilityMeasure (X t × Y t) =>
        (q : Measure (X t × Y t)).IsCoupling (μ t) (ν t)) (hident n t h)).mpr
          ((B n).isCoupling _)
    · have heq : qs n t = (μ t).prod (ν t) := dite_eq_right h
      exact (congrArg (fun q : ProbabilityMeasure (X t × Y t) =>
        (q : Measure (X t × Y t)).IsCoupling (μ t) (ν t)) heq).mpr
          (Measure.isCoupling_prod _ _)
  obtain ⟨q, hq, hpair⟩ := exists_simultaneous_coupling_pair_limits μ ν qs hqs
  have htail (s t : G) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ N : ℕ, ∀ n, (s : ℝ) ∈ A (φ (n + N)) \ (B (φ (n + N))).exceptional ∧
        (t : ℝ) ∈ A (φ (n + N)) \ (B (φ (n + N))).exceptional := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hφ.tendsto_atTop.eventually ((hgood s s.2).and (hgood t t.2)))
    exact ⟨N, fun n => hN (n + N) (Nat.le_add_left N n)⟩
  have he (t : G) : ∃ e : X t ≃ᵢ Y t,
      (μ t).map e = ν t ∧ q t = (μ t).map (fun x => (x, e x)) := by
    obtain ⟨φ, hφ, hlim, _⟩ := hpair t t
    obtain ⟨N, hN⟩ := htail t t φ hφ
    let ψ (n : ℕ) := φ (n + N)
    have ht (n : ℕ) : (t : ℝ) ∈ A (ψ n) \ (B (ψ n)).exceptional := (hN n).1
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
    have hs (n : ℕ) : (s : ℝ) ∈ A (ψ n) \ (B (ψ n)).exceptional := (hN n).1
    have ht (n : ℕ) : (t : ℝ) ∈ A (ψ n) \ (B (ψ n)).exceptional := (hN n).2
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
    exact map_kernel_eq_of_window_comparison_graph_limits P Q (fun n => A (ψ n))
      (fun n => C (ψ n)) (fun n => B (ψ n))
      ⟨s, hG s.2⟩ ⟨t, hG t.2⟩ hst hs ht (e s) (e t)
      (hr.comp (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N))) hls' hlt' x
  exact ⟨⟨e, hkernel⟩, hmap⟩
end Bamler.MetricFlowPair

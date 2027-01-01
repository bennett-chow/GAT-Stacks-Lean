/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
import RicciFlow.Bamler.MetricFlow.ComparisonProbability
import RicciFlow.Bamler.MetricFlow.CorrespondenceCostModulus
import RicciFlow.MeasureTheory.Measure.CouplingGraphLimit
import RicciFlow.MeasureTheory.Measure.ExtendedVanishingCost
import RicciFlow.MeasureTheory.Measure.SupportOpenPositive
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientAlignment
/-! # Backward-kernel compatibility of comparison graph limits
The original terminal coupling controls every earlier-time cost. Weak graph
limits and full support force the actual kernel pushforward identity.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlowPair
variable {I J : Set ℝ}

/-- Graph limits of the actual comparison couplings at two retained times
force the corresponding isometries to commute with the backward kernel. -/
theorem map_kernel_eq_of_comparison_graph_limits
    (P Q : MetricFlowPair.{u} I) {r : ℕ → ℝ}
    (C : ℕ → BinaryCorrespondence.{u, v} P Q)
    (B : ∀ n, (C n).AdmissibleComparison false true P.conjugate Q.conjugate J (r n))
    (s t : (P.times ∩ Q.times : Set ℝ)) (hst : s ≤ t)
    (hs : ∀ n, (s : ℝ) ∈ I \ (B n).exceptional)
    (ht : ∀ n, (t : ℝ) ∈ I \ (B n).exceptional)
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
  let st (n : ℕ) : (I \ (B n).exceptional : Set ℝ) := ⟨s, hs n⟩
  let tt (n : ℕ) : (I \ (B n).exceptional : Set ℝ) := ⟨t, ht n⟩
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
end Bamler.MetricFlowPair

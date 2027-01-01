/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCompactnessVariance
import RicciFlow.Bamler.MetricFlow.PairProbabilityStability
import RicciFlow.Bamler.MetricFlow.PairConcentrationStability
/-! # An actual controlled representative of a within-limit -/
universe u v w
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
variable {I A J : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
/-- A within-limit of exact Definition7.1 representatives over an interval
bounded above has an ACTUAL representative satisfying those SAME conditions,
and an actual J-retaining measure-preserving almost-always flow isometry from
the GIVEN limit. Intersect conull concentration and probability-control domains;
retain the exact terminal/left-limit alternative and the factor V*r^2. No
all-times source completion or replacement endpoint hypothesis is required. -/
theorem ConvergesWithin.exists_compactnessBounds_aeIsometry
    {P : Option ℕ → MetricFlowPair.{u} I}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    [∀ t, CompleteSpace (C.Space t)] [∀ t, SeparableSpace (C.Space t)]
    (h : ConvergesWithin P C J) (hI : OrdConnected I) (hbounded : BddAbove I)
    (hP : ∀ n, (P (some n)).CompactnessBounds J H V b r) :
    ∃ Q : MetricFlowPair.{u} I, Q.CompactnessBounds J H V b r ∧
      ∃ e : AEIsometry (P none) Q, e.IsFullyDefinedOn J := by
  obtain ⟨G₀, hG₀, hnull₀, hJ₀, hconc₀⟩ :=
    h.exists_conull_isHConcentrated (fun n => (hP n).concentrated)
  obtain ⟨κ, _, E, _, hE, _, hnullE, _, hconv, _⟩ := h.exists_subsequence_timewise
  let : ∀ t, SeparableSpace ((C.reindex (Option.map κ)).Space t) :=
    fun t => inferInstanceAs (SeparableSpace (C.Space t))
  let G := G₀ \ ⋂ N, E N
  have hG : G ⊆ (P none).times := sdiff_subset.trans hG₀
  have hnull : volume (I \ G) = 0 := by
    apply measure_mono_null (t := (I \ G₀) ∪ (⋂ N, E N)) _ (measure_union_null hnull₀ hnullE)
    intro t ht
    by_cases htG : t ∈ G₀
    · right
      by_contra hn
      exact ht.2 ⟨htG, hn⟩
    · exact Or.inl ⟨ht.1, htG⟩
  have hJ : J ⊆ G := by
    intro t ht
    exact ⟨hJ₀ ht, fun hbad => ((hE 0).2 ht).2 (mem_iInter.mp hbad 0)⟩
  have hconc : ((P none).flow.restrict hG).IsHConcentrated H := by
    intro s t hst x y
    exact hconc₀ ⟨s, s.2.1⟩ ⟨t, t.2.1⟩ hst x y
  have hvar (t : G) (htT : (t : ℝ) < sSup I) :
      (P none).conjugate.variance ⟨t, hG t.2⟩ ≤
        ENNReal.ofReal ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t)) := by
    obtain ⟨N, hN⟩ : ∃ N, (t : ℝ) ∉ E N := by
      simpa only [mem_iInter, not_forall] using t.2.2
    apply (hconv N).variance_le ⟨t, hG t.2⟩ ⟨(P none).subset (hG t.2), hN⟩
    intro n ht
    exact (hP (κ n)).variance_le_of_lt hI hbounded ⟨t, ht⟩ htT
  let Q := (P none).conullRestrict hG hnull
  have hQ : Q.CompactnessBounds J H V b r := by
    refine ⟨hJ, hconc, ?_, ?_⟩
    · intro hT
      apply h.hasVarianceMassBounds ⟨sSup I, hG (hJ hT)⟩ hT
      intro n ht
      exact (hP n).terminal hT
    · intro _hT
      exact Q.conjugate.leftVarianceLimsup_le_of_variance_bound hvar
  exact ⟨Q, hQ, (P none).conullRestrictIsometry hG hnull, hJ⟩
end Bamler.MetricFlowPair

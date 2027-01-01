/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.AdjoinRealizedEndpoint
import RicciFlow.Bamler.MetricFlow.GeneralFutureEndpoint
import RicciFlow.Bamler.MetricFlow.EmptyTimeExtension
/-! # Extension at any single missing right-limit time -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Every missing right-limit time can be added to an H-concentrated metric flow,
preserving the entire old flow and the same H. The new slice is future continuous
and has full intrinsic support. Empty old futures are allowed. -/
theorem exists_adjoin_right_limit_time
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    {a : ℝ} (ha : a ∈ rightLimitClosure I) (haI : a ∉ I) :
    ∃ P : MetricFlow.{u} ({a} ∪ I), P.IsHConcentrated H ∧
      Nonempty (FlowIsometricEmbedding F P (fun _ ht => Or.inr ht)) ∧
      P.IsFutureContinuousAt ⟨a, Or.inl rfl⟩ ∧ P.sliceSupport ⟨a, Or.inl rfl⟩ = univ ∧
      ((∀ T : I, a < (T : ℝ) → IsEmpty (F.Slice T)) →
        IsEmpty (P.Slice ⟨a, Or.inl rfl⟩)) := by
  classical
  by_cases hpoint : ∃ T : I, a < (T : ℝ) ∧ Nonempty (F.Slice T)
  · obtain ⟨T, haT, ⟨w⟩⟩ := hpoint
    obtain ⟨r, _, har, hr, G, hG, hc, e, he, i, hi, hlim⟩ :=
      F.exists_future_continuous_endpoint hF ha haI
    obtain ⟨K, β, hβ, hmap, P, hP, hsupport, hcP, j₀, j, hold, hin, hout⟩ :=
      F.exists_adjoin_intermediate_of_realized_endpoint hF haI G hG
        (hc.future G _) e he r har hr i hi hlim ⟨T, haT⟩ w
    exact ⟨P, hP, ⟨⟨j, hold⟩⟩, hcP, hsupport, fun hE => False.elim ((hE T haT).false w)⟩
  · have hEmpty : ∀ s ∈ ({a} ∪ I) \ I, ∀ T : I, s < (T : ℝ) → IsEmpty (F.Slice T) := by
      intro s hs T hst
      have hsa : s = a := hs.1.resolve_right hs.2
      subst s
      exact ⟨fun x => hpoint ⟨T, hst, ⟨x⟩⟩⟩
    obtain ⟨P, hP, e, hnew⟩ := F.exists_extend_by_empty_slices hF
      (show I ⊆ {a} ∪ I from fun _ ht => Or.inr ht) hEmpty
    obtain ⟨hE, hc, hsupport⟩ := hnew ⟨a, Or.inl rfl⟩ haI
    exact ⟨P, hP, e, hc.future P _, hsupport, fun _ => hE⟩
end Bamler.MetricFlow

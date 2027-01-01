/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.EndpointAssembly
import RicciFlow.Bamler.MetricFlow.EndpointSystemContinuity
import RicciFlow.Bamler.MetricFlow.EmptyTimeExtension
import RicciFlow.Bamler.MetricFlow.FutureCompletion
import RicciFlow.Bamler.MetricFlow.FlowEmbeddingComposition
/-! # General future completion with the original concentration constant -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Every H-concentrated metric flow has a future completion with the same H.
New times with no nonempty original future slice can be chosen to have empty slices. -/
theorem exists_futureCompletion
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) :
    ∃ C : FutureCompletion F, C.concentrationConstant = H ∧
      ∀ t : rightLimitClosure I, (t : ℝ) ∉ I →
        (∀ T : I, (t : ℝ) < T → IsEmpty (F.Slice T)) → IsEmpty (C.flow.Slice t) := by
  classical
  let N : Set ℝ := {a | a ∈ rightLimitClosure I ∧ a ∉ I ∧
    ∃ T : I, a < (T : ℝ) ∧ Nonempty (F.Slice T)}
  have hNI : Disjoint N I := Set.disjoint_left.mpr (fun _ ha hi => ha.2.1 hi)
  have hsys (a : N) : Nonempty (SupportedEndpointSystem F a H) := by
    obtain ⟨T, hT, ⟨w⟩⟩ := a.property.2.2
    exact F.exists_supportedEndpointSystem hF a.property.1 a.property.2.1 ⟨T, hT⟩ w
  let A (a : N) := Classical.choice (hsys a)
  obtain ⟨_, P, hP, f, j, hin, _, _⟩ :=
    F.exists_extension_of_supportedEndpointSystems hF hNI A
  have hPJ : I ∪ N ⊆ rightLimitClosure I := by
    intro t ht
    rcases ht with ht | ht
    · exact subset_rightLimitClosure I ht
    · exact ht.1
  have hempty : ∀ s ∈ rightLimitClosure I \ (I ∪ N),
      ∀ t : ↥(I ∪ N), s < (t : ℝ) → IsEmpty (P.Slice t) := by
    intro s hs t hst
    refine ⟨fun x => hs.2 (Or.inr ⟨hs.1, fun hi => hs.2 (Or.inl hi), ?_⟩)⟩
    rcases t.property with ht | ht
    · exact ⟨⟨t, ht⟩, hst, ⟨(f.slice ⟨t, ht⟩).symm x⟩⟩
    · obtain ⟨U, hU, hp⟩ := ht.2.2
      exact ⟨U, hst.trans hU, hp⟩
  obtain ⟨Q, hQ, ⟨g⟩, hnew⟩ := P.exists_extend_by_empty_slices hP hPJ hempty
  let fQ : FlowIsometricEmbedding F Q (subset_rightLimitClosure I) :=
    FlowIsometricEmbedding.trans f g
  let e (t : ↥(I ∪ N)) : P.Slice t ≃ᵢ Q.Slice ⟨t, hPJ t.property⟩ := g.slice t
  let jQ (a : N) : (A a).Slice ≃ᵢ Q.Slice ⟨a, a.property.1⟩ :=
    (j a).trans (e ⟨a, Or.inr a.property⟩)
  have hinQ (a : N) (U : {t : I // (a : ℝ) < (t : ℝ)}) (z : F.Slice U.1) :
      ((A a).incoming U z).map (jQ a) =
        Q.kernel ⟨a, a.property.1⟩ ⟨U.1, subset_rightLimitClosure I U.1.property⟩
          U.property.le (fQ.slice U.1 z) := by
    change ((A a).incoming U z).map (e ⟨a, Or.inr a.property⟩ ∘ j a) = _
    rw [← Measure.map_map (e ⟨a, Or.inr a.property⟩).continuous.measurable
      (j a).continuous.measurable]
    have hh := congrArg (fun μ : Measure (P.Slice ⟨a, Or.inr a.property⟩) =>
      μ.map (e ⟨a, Or.inr a.property⟩)) (hin a U z)
    exact hh.trans (g.map_kernel ⟨a, Or.inr a.property⟩
      ⟨U.1, Or.inl U.1.property⟩ U.property.le (f.slice U.1 z))
  have hc (t : rightLimitClosure I) (ht : (t : ℝ) ∉ I) : Q.IsFutureContinuousAt t := by
    by_cases htN : (t : ℝ) ∈ N
    · exact (A ⟨t, htN⟩).futureContinuous_of_incoming_map Q hQ
        (subset_rightLimitClosure I) t.property fQ (jQ ⟨t, htN⟩) (hinQ ⟨t, htN⟩)
    · exact (hnew t (fun h => h.elim ht htN)).2.1.future Q t
  have hs (t : rightLimitClosure I) (ht : (t : ℝ) ∉ I) : Q.sliceSupport t = univ := by
    by_cases htN : (t : ℝ) ∈ N
    · exact (A ⟨t, htN⟩).fullSupport_of_incoming_map Q
        (subset_rightLimitClosure I) t.property fQ (jQ ⟨t, htN⟩) (hinQ ⟨t, htN⟩)
    · exact (hnew t (fun h => h.elim ht htN)).2.2
  refine ⟨⟨Q, fQ, hc, H, hQ, hs⟩, rfl, ?_⟩
  intro t ht hE
  apply (hnew t ?_).1
  rintro (hi | hn)
  · exact ht hi
  · obtain ⟨T, hT, ⟨w⟩⟩ := hn.2.2
    exact (hE T hT).false w
end Bamler.MetricFlow

/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportTimeRestriction
import RicciFlow.Bamler.MetricFlow.SupportFlowIsometry
import RicciFlow.Bamler.MetricFlow.SupportConcentration
import RicciFlow.Bamler.MetricFlow.ClosedSliceContinuity
import RicciFlow.Bamler.MetricFlow.FutureCompletion

/-!
# The support of an existing future completion

On an interval time domain, the support of an actual future completion is a
future completion of the original support flow. For arbitrary time sets the
same construction applies to completions with the empty-new-slice property
supplied by `exists_futureCompletion`. Both adapters preserve the original
slice maps and concentration constant. They use the already constructed
completion, including its actual kernels and future continuity.
-/

open MeasureTheory Set

universe u

namespace Bamler.MetricFlow

private theorem future_interpolation_in_rightLimitClosure {I : Set ℝ}
    (hI : OrdConnected I) (s : I) (t : rightLimitClosure I) (hst : (s : ℝ) < t) :
    ∃ r : I, s < r ∧ (r : ℝ) ≤ t := by
  obtain ⟨u, hu, _, htu, _⟩ := t.property
  obtain ⟨r, hsr, hrt⟩ := exists_between hst
  exact ⟨⟨r, hI.out s.property (hu 0) ⟨hsr.le, hrt.le.trans (htu 0)⟩⟩,
    hsr, hrt.le⟩

namespace FutureCompletion

variable {I : Set ℝ} {F : MetricFlow.{u} I}

private noncomputable def supportFlowOfEmbedding (C : FutureCompletion F)
    (e : FlowIsometricEmbedding F.supportFlow C.flow.supportFlow (subset_rightLimitClosure I)) :
    FutureCompletion F.supportFlow where
  flow := C.flow.supportFlow
  embedding := e
  futureContinuous t ht :=
    IsFutureContinuousAt.restrictClosedSlices C.flow C.flow.sliceSupport
      C.flow.isClosed_sliceSupport (fun _ => Subset.rfl) t (C.futureContinuous t ht)
  concentrationConstant := C.concentrationConstant
  concentrated := C.concentrated.supportFlow C.flow
  fullSupport t _ := C.flow.supportFlow_sliceSupport t

/-- The intrinsic-support flow of an existing future completion is a future
completion of the original support flow, on an interval time domain. -/
noncomputable def supportFlow (C : FutureCompletion F) (hI : OrdConnected I) :
    FutureCompletion F.supportFlow :=
  C.supportFlowOfEmbedding (C.embedding.supportFlow.trans
    (C.flow.supportFlowRestrictIsometryOfFutureInterpolation (subset_rightLimitClosure I)
      (future_interpolation_in_rightLimitClosure hI)).symm)

/-- This is the actual support of the supplied completion, not an unrelated
choice of a second completion. -/
theorem supportFlow_flow (C : FutureCompletion F) (hI : OrdConnected I) :
    (C.supportFlow hI).flow = C.flow.supportFlow := rfl

/-- Support completion retains the exact original concentration constant. -/
theorem supportFlow_concentrationConstant (C : FutureCompletion F) (hI : OrdConnected I) :
    (C.supportFlow hI).concentrationConstant = C.concentrationConstant := rfl

/-- The old-time embedding keeps the original ambient slice map. -/
theorem supportFlow_embedding_coe (C : FutureCompletion F) (hI : OrdConnected I)
    (t : I) (x : F.supportFlow.Slice t) :
    ((C.supportFlow hI).embedding.slice t x).val = C.embedding.slice t x.val := rfl

private noncomputable def supportRestrictionIsometryOfEmptyNewSlices
    (C : FutureCompletion F)
    (hE : ∀ t : rightLimitClosure I, (t : ℝ) ∉ I →
      (∀ T : I, (t : ℝ) < T → IsEmpty (F.Slice T)) → IsEmpty (C.flow.Slice t)) :
    FlowIsometry (C.flow.supportFlow.restrict (subset_rightLimitClosure I))
      (C.flow.restrict (subset_rightLimitClosure I)).supportFlow :=
  C.flow.supportFlowRestrictIsometry (subset_rightLimitClosure I) fun s => by
    by_cases hf : ∃ t : rightLimitClosure I,
        (⟨s, subset_rightLimitClosure I s.property⟩ : rightLimitClosure I) < t ∧
          Nonempty (C.flow.Slice t)
    · obtain ⟨t, hst, ⟨x⟩⟩ := hf
      by_cases ht : (t : ℝ) ∈ I
      · exact Or.inl ⟨⟨t, ht⟩, hst, ⟨x⟩⟩
      · by_cases hN : ∃ T : I, (t : ℝ) < T ∧ Nonempty (F.Slice T)
        · obtain ⟨T, htT, ⟨y⟩⟩ := hN
          exact Or.inl ⟨T, (show (s : ℝ) < t from hst).trans htT,
            ⟨C.embedding.slice T y⟩⟩
        · exact False.elim ((hE t ht (fun T hT =>
            ⟨fun y => hN ⟨T, hT, ⟨y⟩⟩⟩)).false x)
    · exact Or.inr (C.flow.sliceSupport_eq_univ_of_no_future_point
        ⟨s, subset_rightLimitClosure I s.property⟩ hf)

/-- For arbitrary time sets, the completion supplied by `exists_futureCompletion`
has empty newly added slices whenever its original future is empty. Under that
exact supplier property, its actual support flow completes the original support
flow, with no interval or global nonemptiness assumption. -/
noncomputable def supportFlowOfEmptyNewSlices (C : FutureCompletion F)
    (hE : ∀ t : rightLimitClosure I, (t : ℝ) ∉ I →
      (∀ T : I, (t : ℝ) < T → IsEmpty (F.Slice T)) → IsEmpty (C.flow.Slice t)) :
    FutureCompletion F.supportFlow :=
  C.supportFlowOfEmbedding (C.embedding.supportFlow.trans
    (C.supportRestrictionIsometryOfEmptyNewSlices hE).symm)

/-- The arbitrary-time adapter uses the support of the supplied completed flow. -/
theorem supportFlowOfEmptyNewSlices_flow (C : FutureCompletion F)
    (hE : ∀ t : rightLimitClosure I, (t : ℝ) ∉ I →
      (∀ T : I, (t : ℝ) < T → IsEmpty (F.Slice T)) → IsEmpty (C.flow.Slice t)) :
    (C.supportFlowOfEmptyNewSlices hE).flow = C.flow.supportFlow := rfl

/-- The arbitrary-time adapter retains the original concentration constant. -/
theorem supportFlowOfEmptyNewSlices_concentrationConstant (C : FutureCompletion F)
    (hE : ∀ t : rightLimitClosure I, (t : ℝ) ∉ I →
      (∀ T : I, (t : ℝ) < T → IsEmpty (F.Slice T)) → IsEmpty (C.flow.Slice t)) :
    (C.supportFlowOfEmptyNewSlices hE).concentrationConstant = C.concentrationConstant := rfl

/-- The arbitrary-time adapter retains the original embedding on ambient points. -/
theorem supportFlowOfEmptyNewSlices_embedding_coe (C : FutureCompletion F)
    (hE : ∀ t : rightLimitClosure I, (t : ℝ) ∉ I →
      (∀ T : I, (t : ℝ) < T → IsEmpty (F.Slice T)) → IsEmpty (C.flow.Slice t))
    (t : I) (x : F.supportFlow.Slice t) :
    ((C.supportFlowOfEmptyNewSlices hE).embedding.slice t x).val =
      C.embedding.slice t x.val := rfl

end FutureCompletion

end Bamler.MetricFlow

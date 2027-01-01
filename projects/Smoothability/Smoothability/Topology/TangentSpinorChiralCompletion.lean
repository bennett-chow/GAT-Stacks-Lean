/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorChiralNorms
public import Smoothability.Topology.TangentSpinorQuaternionicCompletion

/-! # Original chiral projections on the existing Hilbert completions -/
public section
noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (s : TangentSpinLift I M)
local instance chiralCompletionBundle : FiberBundle (Fin 4 → ℂ) s.spinorCore.Fiber :=
  s.spinorSmoothAtlas

/-- Extension of the actual native positive projection for the original L2 norm. -/
@[expose] def spinorL2Positive : s.SpinorL2 →L[ℂ] s.SpinorL2 :=
  (s.spinorL2Embedding.toContinuousLinearMap.comp
    s.smoothSpinorL2PositiveBounded).fromCompletion

/-- The completed projection agrees with the original native bundle projection. -/
theorem spinorL2Positive_embedding (ψ : s.SmoothSpinorL2) :
    s.spinorL2Positive (s.spinorL2Embedding ψ) =
      s.spinorL2Embedding (s.smoothSpinorL2Positive ψ) :=
  ContinuousLinearMap.fromCompletion_apply_coe _ ψ

/-- Idempotence is derived from the original projection and native density. -/
theorem spinorL2Positive_idem (u : s.SpinorL2) :
    s.spinorL2Positive (s.spinorL2Positive u) = s.spinorL2Positive u := by
  refine s.denseRange_spinorL2Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorL2Positive_embedding, s.spinorL2Positive_embedding]
  exact congrArg s.spinorL2Embedding (s.nativeSpinorPositive_idem ψ)

/-- Extension of the actual native negative projection for the original L2 norm. -/
@[expose] def spinorL2Negative : s.SpinorL2 →L[ℂ] s.SpinorL2 :=
  (s.spinorL2Embedding.toContinuousLinearMap.comp
    s.smoothSpinorL2NegativeBounded).fromCompletion

/-- The completed projection agrees with the original native bundle projection. -/
theorem spinorL2Negative_embedding (ψ : s.SmoothSpinorL2) :
    s.spinorL2Negative (s.spinorL2Embedding ψ) =
      s.spinorL2Embedding (s.smoothSpinorL2Negative ψ) :=
  ContinuousLinearMap.fromCompletion_apply_coe _ ψ

/-- Idempotence is derived from the original projection and native density. -/
theorem spinorL2Negative_idem (u : s.SpinorL2) :
    s.spinorL2Negative (s.spinorL2Negative u) = s.spinorL2Negative u := by
  refine s.denseRange_spinorL2Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorL2Negative_embedding, s.spinorL2Negative_embedding]
  exact congrArg s.spinorL2Embedding (s.nativeSpinorNegative_idem ψ)

/-- The two extended original projections reconstruct every completed element. -/
theorem spinorL2Positive_add_negative (u : s.SpinorL2) :
    s.spinorL2Positive u + s.spinorL2Negative u = u := by
  refine s.denseRange_spinorL2Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorL2Positive_embedding, s.spinorL2Negative_embedding, ← map_add]
  exact congrArg s.spinorL2Embedding (s.nativeSpinorPositive_add_negative ψ)

/-- Opposite original chiral projections have zero composite on the whole completion. -/
theorem spinorL2Positive_negative (u : s.SpinorL2) :
    s.spinorL2Positive (s.spinorL2Negative u) = 0 := by
  refine s.denseRange_spinorL2Embedding.induction_on u
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro ψ
  rw [s.spinorL2Negative_embedding, s.spinorL2Positive_embedding]
  calc
    _ = s.spinorL2Embedding 0 :=
      congrArg s.spinorL2Embedding (s.nativeSpinorPositive_negative ψ)
    _ = 0 := map_zero _

/-- The already accepted full quaternionic map commutes with the actual projection. -/
theorem spinorL2Positive_quaternionic (u : s.SpinorL2) :
    s.spinorL2Positive (s.spinorL2Quaternionic u) =
      s.spinorL2Quaternionic (s.spinorL2Positive u) := by
  refine s.denseRange_spinorL2Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorL2Quaternionic_embedding, s.spinorL2Positive_embedding,
    s.spinorL2Positive_embedding, s.spinorL2Quaternionic_embedding]
  apply congrArg s.spinorL2Embedding
  apply ContMDiffSection.ext
  intro x
  exact congrArg Subtype.val
    (PositiveCliffordQuaternionic.positiveChiralProjection_quaternionic (s.toSpinorSection ψ x))

/-- Opposite original chiral projections have zero composite on the whole completion. -/
theorem spinorL2Negative_positive (u : s.SpinorL2) :
    s.spinorL2Negative (s.spinorL2Positive u) = 0 := by
  refine s.denseRange_spinorL2Embedding.induction_on u
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro ψ
  rw [s.spinorL2Positive_embedding, s.spinorL2Negative_embedding]
  calc
    _ = s.spinorL2Embedding 0 :=
      congrArg s.spinorL2Embedding (s.nativeSpinorNegative_positive ψ)
    _ = 0 := map_zero _

/-- The already accepted full quaternionic map commutes with the actual projection. -/
theorem spinorL2Negative_quaternionic (u : s.SpinorL2) :
    s.spinorL2Negative (s.spinorL2Quaternionic u) =
      s.spinorL2Quaternionic (s.spinorL2Negative u) := by
  refine s.denseRange_spinorL2Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorL2Quaternionic_embedding, s.spinorL2Negative_embedding,
    s.spinorL2Negative_embedding, s.spinorL2Quaternionic_embedding]
  apply congrArg s.spinorL2Embedding
  apply ContMDiffSection.ext
  intro x
  exact congrArg Subtype.val
    (PositiveCliffordQuaternionic.negativeChiralProjection_quaternionic (s.toSpinorSection ψ x))

/-- Extension of the actual native positive projection for the original H1 norm. -/
@[expose] def spinorH1Positive : s.SpinorH1 →L[ℂ] s.SpinorH1 :=
  (s.spinorH1Embedding.toContinuousLinearMap.comp
    s.smoothSpinorH1PositiveBounded).fromCompletion

/-- The completed projection agrees with the original native bundle projection. -/
theorem spinorH1Positive_embedding (ψ : s.SmoothSpinorH1) :
    s.spinorH1Positive (s.spinorH1Embedding ψ) =
      s.spinorH1Embedding (s.smoothSpinorH1Positive ψ) :=
  ContinuousLinearMap.fromCompletion_apply_coe _ ψ

/-- Idempotence is derived from the original projection and native density. -/
theorem spinorH1Positive_idem (u : s.SpinorH1) :
    s.spinorH1Positive (s.spinorH1Positive u) = s.spinorH1Positive u := by
  refine s.denseRange_spinorH1Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorH1Positive_embedding, s.spinorH1Positive_embedding]
  exact congrArg s.spinorH1Embedding (s.nativeSpinorPositive_idem ψ)

/-- Extension of the actual native negative projection for the original H1 norm. -/
@[expose] def spinorH1Negative : s.SpinorH1 →L[ℂ] s.SpinorH1 :=
  (s.spinorH1Embedding.toContinuousLinearMap.comp
    s.smoothSpinorH1NegativeBounded).fromCompletion

/-- The completed projection agrees with the original native bundle projection. -/
theorem spinorH1Negative_embedding (ψ : s.SmoothSpinorH1) :
    s.spinorH1Negative (s.spinorH1Embedding ψ) =
      s.spinorH1Embedding (s.smoothSpinorH1Negative ψ) :=
  ContinuousLinearMap.fromCompletion_apply_coe _ ψ

/-- Idempotence is derived from the original projection and native density. -/
theorem spinorH1Negative_idem (u : s.SpinorH1) :
    s.spinorH1Negative (s.spinorH1Negative u) = s.spinorH1Negative u := by
  refine s.denseRange_spinorH1Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorH1Negative_embedding, s.spinorH1Negative_embedding]
  exact congrArg s.spinorH1Embedding (s.nativeSpinorNegative_idem ψ)

/-- The two extended original projections reconstruct every completed element. -/
theorem spinorH1Positive_add_negative (u : s.SpinorH1) :
    s.spinorH1Positive u + s.spinorH1Negative u = u := by
  refine s.denseRange_spinorH1Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorH1Positive_embedding, s.spinorH1Negative_embedding, ← map_add]
  exact congrArg s.spinorH1Embedding (s.nativeSpinorPositive_add_negative ψ)

/-- Opposite original chiral projections have zero composite on the whole completion. -/
theorem spinorH1Positive_negative (u : s.SpinorH1) :
    s.spinorH1Positive (s.spinorH1Negative u) = 0 := by
  refine s.denseRange_spinorH1Embedding.induction_on u
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro ψ
  rw [s.spinorH1Negative_embedding, s.spinorH1Positive_embedding]
  calc
    _ = s.spinorH1Embedding 0 :=
      congrArg s.spinorH1Embedding (s.nativeSpinorPositive_negative ψ)
    _ = 0 := map_zero _

/-- The already accepted full quaternionic map commutes with the actual projection. -/
theorem spinorH1Positive_quaternionic (u : s.SpinorH1) :
    s.spinorH1Positive (s.spinorH1Quaternionic u) =
      s.spinorH1Quaternionic (s.spinorH1Positive u) := by
  refine s.denseRange_spinorH1Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorH1Quaternionic_embedding, s.spinorH1Positive_embedding,
    s.spinorH1Positive_embedding, s.spinorH1Quaternionic_embedding]
  apply congrArg s.spinorH1Embedding
  apply ContMDiffSection.ext
  intro x
  exact congrArg Subtype.val
    (PositiveCliffordQuaternionic.positiveChiralProjection_quaternionic (s.toH1SpinorSection ψ x))

/-- Opposite original chiral projections have zero composite on the whole completion. -/
theorem spinorH1Negative_positive (u : s.SpinorH1) :
    s.spinorH1Negative (s.spinorH1Positive u) = 0 := by
  refine s.denseRange_spinorH1Embedding.induction_on u
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro ψ
  rw [s.spinorH1Positive_embedding, s.spinorH1Negative_embedding]
  calc
    _ = s.spinorH1Embedding 0 :=
      congrArg s.spinorH1Embedding (s.nativeSpinorNegative_positive ψ)
    _ = 0 := map_zero _

/-- The already accepted full quaternionic map commutes with the actual projection. -/
theorem spinorH1Negative_quaternionic (u : s.SpinorH1) :
    s.spinorH1Negative (s.spinorH1Quaternionic u) =
      s.spinorH1Quaternionic (s.spinorH1Negative u) := by
  refine s.denseRange_spinorH1Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorH1Quaternionic_embedding, s.spinorH1Negative_embedding,
    s.spinorH1Negative_embedding, s.spinorH1Quaternionic_embedding]
  apply congrArg s.spinorH1Embedding
  apply ContMDiffSection.ext
  intro x
  exact congrArg Subtype.val
    (PositiveCliffordQuaternionic.negativeChiralProjection_quaternionic (s.toH1SpinorSection ψ x))

/-- The original H1-to-L2 realization preserves actual positive chirality. -/
theorem spinorH1ToL2_positive (u : s.SpinorH1) :
    s.spinorH1ToL2 (s.spinorH1Positive u) =
      s.spinorL2Positive (s.spinorH1ToL2 u) := by
  refine s.denseRange_spinorH1Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorH1Positive_embedding, s.spinorH1ToL2_embedding,
    s.spinorH1ToL2_embedding, s.spinorL2Positive_embedding]
  rfl

/-- The original H1-to-L2 realization preserves actual negative chirality. -/
theorem spinorH1ToL2_negative (u : s.SpinorH1) :
    s.spinorH1ToL2 (s.spinorH1Negative u) =
      s.spinorL2Negative (s.spinorH1ToL2 u) := by
  refine s.denseRange_spinorH1Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorH1Negative_embedding, s.spinorH1ToL2_embedding,
    s.spinorH1ToL2_embedding, s.spinorL2Negative_embedding]
  rfl

end Smoothability.TangentSpinLift

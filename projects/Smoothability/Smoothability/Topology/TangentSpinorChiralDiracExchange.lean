/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorChiralCompletion
public import Smoothability.Topology.TangentChiralDirac

/-! # The original native and completed Dirac maps exchange actual chirality -/
public section
noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance chiralExchangeBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance chiralExchangePositiveBundle :
    FiberBundle (Module.End.eigenspace (Matrix.toLin' PositiveCliffordQuaternionic.chirality) 1)
      (s.chiralSpinorCore 1).Fiber := s.chiralSpinorSmoothAtlas 1
local instance chiralExchangeNegativeBundle :
    FiberBundle (Module.End.eigenspace (Matrix.toLin' PositiveCliffordQuaternionic.chirality) (-1))
      (s.chiralSpinorCore (-1)).Fiber := s.chiralSpinorSmoothAtlas (-1)

/-- The full native Dirac output of a positive projection is already negative. -/
theorem smoothSpinorH1Dirac_positive_fixed (ψ : s.SmoothSpinorH1) :
    s.smoothSpinorL2Negative (s.smoothSpinorH1Dirac (s.smoothSpinorH1Positive ψ)) =
      s.smoothSpinorH1Dirac (s.smoothSpinorH1Positive ψ) := by
  apply ContMDiffSection.ext
  intro x
  exact congrArg (fun z : s.spinorCore.TotalSpace => (id (α := S) z.2))
    (s.positiveSpinorDirac_inclusion x
      (fun y => (s.positiveSpinorProjection ⟨y, s.toH1SpinorSection ψ y⟩).2)
      (((s.contMDiff_positiveSpinorProjection.comp
        (s.toH1SpinorSection ψ).contMDiff) x).mdifferentiableAt
        (by simp)))

/-- The full native Dirac output of a negative projection is already positive. -/
theorem smoothSpinorH1Dirac_negative_fixed (ψ : s.SmoothSpinorH1) :
    s.smoothSpinorL2Positive (s.smoothSpinorH1Dirac (s.smoothSpinorH1Negative ψ)) =
      s.smoothSpinorH1Dirac (s.smoothSpinorH1Negative ψ) := by
  apply ContMDiffSection.ext
  intro x
  exact congrArg (fun z : s.spinorCore.TotalSpace => (id (α := S) z.2))
    (s.negativeSpinorDirac_inclusion x
      (fun y => (s.negativeSpinorProjection ⟨y, s.toH1SpinorSection ψ y⟩).2)
      (((s.contMDiff_negativeSpinorProjection.comp
        (s.toH1SpinorSection ψ).contMDiff) x).mdifferentiableAt
        (by simp)))

/-- Native positive-domain Dirac is exactly the negative output projection of original Dirac. -/
theorem smoothSpinorH1Dirac_positive (ψ : s.SmoothSpinorH1) :
    s.smoothSpinorH1Dirac (s.smoothSpinorH1Positive ψ) =
      s.smoothSpinorL2Negative (s.smoothSpinorH1Dirac ψ) := by
  have he : s.smoothSpinorH1Dirac ψ =
      s.smoothSpinorH1Dirac (s.smoothSpinorH1Positive ψ) +
        s.smoothSpinorH1Dirac (s.smoothSpinorH1Negative ψ) := by
    rw [← map_add]
    exact congrArg s.smoothSpinorH1Dirac (s.nativeSpinorPositive_add_negative ψ).symm
  rw [he, map_add, s.smoothSpinorH1Dirac_positive_fixed]
  have hz : s.smoothSpinorL2Negative
      (s.smoothSpinorH1Dirac (s.smoothSpinorH1Negative ψ)) = 0 := by
    rw [← s.smoothSpinorH1Dirac_negative_fixed ψ]
    exact s.nativeSpinorNegative_positive _
  rw [hz, add_zero]

/-- Native negative-domain Dirac is exactly the positive output projection of original Dirac. -/
theorem smoothSpinorH1Dirac_negative (ψ : s.SmoothSpinorH1) :
    s.smoothSpinorH1Dirac (s.smoothSpinorH1Negative ψ) =
      s.smoothSpinorL2Positive (s.smoothSpinorH1Dirac ψ) := by
  have he : s.smoothSpinorH1Dirac ψ =
      s.smoothSpinorH1Dirac (s.smoothSpinorH1Positive ψ) +
        s.smoothSpinorH1Dirac (s.smoothSpinorH1Negative ψ) := by
    rw [← map_add]
    exact congrArg s.smoothSpinorH1Dirac (s.nativeSpinorPositive_add_negative ψ).symm
  rw [he, map_add, s.smoothSpinorH1Dirac_negative_fixed]
  have hz : s.smoothSpinorL2Positive
      (s.smoothSpinorH1Dirac (s.smoothSpinorH1Positive ψ)) = 0 := by
    rw [← s.smoothSpinorH1Dirac_positive_fixed ψ]
    exact s.nativeSpinorPositive_negative _
  rw [hz, zero_add]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- Every original H1 element satisfies the actual positive-to-negative Dirac square. -/
theorem spinorH1Dirac_positive (u : s.SpinorH1) :
    s.spinorH1Dirac (s.spinorH1Positive u) =
      s.spinorL2Negative (s.spinorH1Dirac u) := by
  refine s.denseRange_spinorH1Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorH1Positive_embedding, s.spinorH1Dirac_embedding,
    s.spinorH1Dirac_embedding, s.spinorL2Negative_embedding]
  exact congrArg s.spinorL2Embedding (s.smoothSpinorH1Dirac_positive ψ)

/-- Every original H1 element satisfies the reverse actual Dirac square. -/
theorem spinorH1Dirac_negative (u : s.SpinorH1) :
    s.spinorH1Dirac (s.spinorH1Negative u) =
      s.spinorL2Positive (s.spinorH1Dirac u) := by
  refine s.denseRange_spinorH1Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorH1Negative_embedding, s.spinorH1Dirac_embedding,
    s.spinorH1Dirac_embedding, s.spinorL2Positive_embedding]
  exact congrArg s.spinorL2Embedding (s.smoothSpinorH1Dirac_negative ψ)

end Smoothability.TangentSpinLift

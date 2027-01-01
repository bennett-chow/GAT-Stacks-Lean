/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorQuaternionicHilbert

/-! # Original quaternionic symmetry preserves the actual completed Dirac domain -/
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
local instance quaternionicCompletionBundle : FiberBundle (Fin 4 → ℂ) s.spinorCore.Fiber :=
  s.spinorSmoothAtlas

/-- Canonical extension of the actual native symmetry to the OLD original L2 space. -/
@[expose] def spinorL2Quaternionic : s.SpinorL2 →ₛₗᵢ[starRingEnd ℂ] s.SpinorL2 :=
  s.smoothSpinorL2Quaternionic.completion

/-- The same original symmetry extends isometrically to the actual intrinsic H1 domain. -/
@[expose] def spinorH1Quaternionic : s.SpinorH1 →ₛₗᵢ[starRingEnd ℂ] s.SpinorH1 :=
  s.smoothSpinorH1Quaternionic.completion

/-- The L2 extension retains its literal original smooth values. -/
theorem spinorL2Quaternionic_embedding (ψ : s.SmoothSpinorL2) :
    s.spinorL2Quaternionic (s.spinorL2Embedding ψ) =
      s.spinorL2Embedding (s.smoothSpinorL2Quaternionic ψ) :=
  LinearIsometry.completion_apply_coe s.smoothSpinorL2Quaternionic ψ

/-- The H1 extension retains the SAME original smooth values. -/
theorem spinorH1Quaternionic_embedding (ψ : s.SmoothSpinorH1) :
    s.spinorH1Quaternionic (s.spinorH1Embedding ψ) =
      s.spinorH1Embedding (s.smoothSpinorH1Quaternionic ψ) :=
  LinearIsometry.completion_apply_coe s.smoothSpinorH1Quaternionic ψ

/-- The original negative square holds on every OLD L2 completion element. -/
theorem spinorL2Quaternionic_sq (u : s.SpinorL2) :
    s.spinorL2Quaternionic (s.spinorL2Quaternionic u) = -u := by
  refine s.denseRange_spinorL2Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorL2Quaternionic_embedding, s.spinorL2Quaternionic_embedding, ← map_neg]
  exact congrArg s.spinorL2Embedding (s.nativeSpinorQuaternionic_sq (s.toSpinorSection ψ))

/-- The original negative square holds on every intrinsic H1 domain element. -/
theorem spinorH1Quaternionic_sq (u : s.SpinorH1) :
    s.spinorH1Quaternionic (s.spinorH1Quaternionic u) = -u := by
  refine s.denseRange_spinorH1Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorH1Quaternionic_embedding, s.spinorH1Quaternionic_embedding, ← map_neg]
  exact congrArg s.spinorH1Embedding (s.nativeSpinorQuaternionic_sq (s.toH1SpinorSection ψ))

/-- The isometric original symmetry is onto OLD L2, with inverse its negative. -/
theorem spinorL2Quaternionic_surjective : Function.Surjective s.spinorL2Quaternionic := by
  intro u
  exact ⟨-s.spinorL2Quaternionic u, by rw [map_neg, s.spinorL2Quaternionic_sq, neg_neg]⟩

/-- It is also onto the actual H1 domain, with the same inverse formula. -/
theorem spinorH1Quaternionic_surjective : Function.Surjective s.spinorH1Quaternionic := by
  intro u
  exact ⟨-s.spinorH1Quaternionic u, by rw [map_neg, s.spinorH1Quaternionic_sq, neg_neg]⟩

/-- Domain realization intertwines the two extensions of the SAME original symmetry. -/
theorem spinorH1ToL2_quaternionic (u : s.SpinorH1) :
    s.spinorH1ToL2 (s.spinorH1Quaternionic u) =
      s.spinorL2Quaternionic (s.spinorH1ToL2 u) := by
  refine s.denseRange_spinorH1Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorH1Quaternionic_embedding, s.spinorH1ToL2_embedding,
    s.spinorH1ToL2_embedding, s.spinorL2Quaternionic_embedding]
  rfl

/-- The actual bounded H1-to-L2 Dirac realization commutes with the original
quaternionic symmetry on EVERY domain element, derived from native density. -/
theorem spinorH1Dirac_quaternionic (u : s.SpinorH1) :
    s.spinorH1Dirac (s.spinorH1Quaternionic u) =
      s.spinorL2Quaternionic (s.spinorH1Dirac u) := by
  refine s.denseRange_spinorH1Embedding.induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro ψ
  rw [s.spinorH1Quaternionic_embedding, s.spinorH1Dirac_embedding,
    s.spinorH1Dirac_embedding, s.spinorL2Quaternionic_embedding]
  apply congrArg s.spinorL2Embedding
  apply ContMDiffSection.ext
  intro x
  exact s.spinorDirac_quaternionic x (s.toH1SpinorSection ψ)
    (((s.toH1SpinorSection ψ).contMDiff x).mdifferentiableAt (by simp))

end Smoothability.TangentSpinLift

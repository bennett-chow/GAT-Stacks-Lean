/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorH1Dirac

/-! # Completion of original spinors in their intrinsic first-order energy -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (s : TangentSpinLift I M)

/-- The Hilbert completion for the full original connection energy. -/
@[expose] def SpinorH1 : Type _ := UniformSpace.Completion s.SmoothSpinorH1
instance spinorH1NormedAddCommGroup : NormedAddCommGroup s.SpinorH1 :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion s.SmoothSpinorH1))
instance spinorH1InnerProductSpace : InnerProductSpace ℂ s.SpinorH1 :=
  inferInstanceAs (InnerProductSpace ℂ (UniformSpace.Completion s.SmoothSpinorH1))
instance spinorH1CompleteSpace : CompleteSpace s.SpinorH1 :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion s.SmoothSpinorH1))

/-- The original smooth sections embed isometrically for the actual H1 energy. -/
@[expose] def spinorH1Embedding : s.SmoothSpinorH1 →ₗᵢ[ℂ] s.SpinorH1 :=
  UniformSpace.Completion.toComplₗᵢ

/-- The native original sections are dense in their actual energy completion. -/
theorem denseRange_spinorH1Embedding : DenseRange s.spinorH1Embedding :=
  UniformSpace.Completion.denseRange_coe

/-- The original completed H1 pairing agrees with the proved native integral pairing. -/
theorem inner_spinorH1Embedding (ψ φ : s.SmoothSpinorH1) :
    inner ℂ (s.spinorH1Embedding ψ) (s.spinorH1Embedding φ) = s.spinorH1Inner ψ φ :=
  UniformSpace.Completion.inner_coe ψ φ

/-- The proved contractive original identity on native energy sections. -/
@[expose] def smoothSpinorH1ToL2Bounded : s.SmoothSpinorH1 →L[ℂ] s.SpinorL2 :=
  (s.spinorL2Embedding.toLinearMap.comp s.smoothSpinorH1ToL2).mkContinuous 1 (by
    intro ψ
    simpa only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
      LinearIsometry.norm_map, one_mul] using s.norm_smoothSpinorH1ToL2_le ψ)

/-- The proved bounded original Dirac map on native energy sections. -/
@[expose] def smoothSpinorH1DiracBounded : s.SmoothSpinorH1 →L[ℂ] s.SpinorL2 :=
  (s.spinorL2Embedding.toLinearMap.comp s.smoothSpinorH1Dirac).mkContinuous 2 (by
    intro ψ
    simpa only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
      LinearIsometry.norm_map] using s.norm_smoothSpinorH1Dirac_le ψ)

/-- The continuous identity from intrinsic H1 to original L2. Injectivity is a
separate connection-closability obligation and is not assumed in this construction. -/
@[expose] def spinorH1ToL2 : s.SpinorH1 →L[ℂ] s.SpinorL2 :=
  (s.smoothSpinorH1ToL2Bounded).fromCompletion

/-- The bounded extension of the SAME original Dirac operator from H1 to L2. -/
@[expose] def spinorH1Dirac : s.SpinorH1 →L[ℂ] s.SpinorL2 :=
  (s.smoothSpinorH1DiracBounded).fromCompletion

/-- The completed identity retains every original smooth input exactly. -/
theorem spinorH1ToL2_embedding (ψ : s.SmoothSpinorH1) :
    s.spinorH1ToL2 (s.spinorH1Embedding ψ) =
      s.spinorL2Embedding (s.smoothSpinorH1ToL2 ψ) :=
  ContinuousLinearMap.fromCompletion_apply_coe (s.smoothSpinorH1ToL2Bounded) ψ

/-- The completed Dirac map agrees exactly with the original native Dirac output. -/
theorem spinorH1Dirac_embedding (ψ : s.SmoothSpinorH1) :
    s.spinorH1Dirac (s.spinorH1Embedding ψ) =
      s.spinorL2Embedding (s.smoothSpinorH1Dirac ψ) :=
  ContinuousLinearMap.fromCompletion_apply_coe (s.smoothSpinorH1DiracBounded) ψ

/-- The identity remains contractive on the whole completion. -/
theorem norm_spinorH1ToL2_le (u : s.SpinorH1) : ‖s.spinorH1ToL2 u‖ ≤ ‖u‖ := by
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (s.spinorH1ToL2.continuous.norm) continuous_norm
  | ih ψ =>
    change ‖s.spinorH1ToL2 (s.spinorH1Embedding ψ)‖ ≤ ‖s.spinorH1Embedding ψ‖
    rw [s.spinorH1ToL2_embedding, s.spinorL2Embedding.norm_map, s.spinorH1Embedding.norm_map]
    exact s.norm_smoothSpinorH1ToL2_le ψ

/-- The actual operator has norm bound two on the whole intrinsic H1 completion. -/
theorem norm_spinorH1Dirac_le (u : s.SpinorH1) : ‖s.spinorH1Dirac u‖ ≤ 2 * ‖u‖ := by
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le (s.spinorH1Dirac.continuous.norm) (continuous_const.mul continuous_norm)
  | ih ψ =>
    change ‖s.spinorH1Dirac (s.spinorH1Embedding ψ)‖ ≤ 2 * ‖s.spinorH1Embedding ψ‖
    rw [s.spinorH1Dirac_embedding, s.spinorL2Embedding.norm_map, s.spinorH1Embedding.norm_map]
    exact s.norm_smoothSpinorH1Dirac_le ψ

/-- Every original smooth L2 section lies in the image of the completed identity,
so its range is dense. This is not an assertion of completed-map injectivity. -/
theorem denseRange_spinorH1ToL2 : DenseRange s.spinorH1ToL2 := by
  apply s.denseRange_spinorL2Embedding.mono
  rintro _ ⟨ψ, rfl⟩
  refine ⟨s.spinorH1Embedding (s.toSpinorSection ψ), ?_⟩
  exact s.spinorH1ToL2_embedding (s.toSpinorSection ψ)

/-- The actual Dirac extension is uniquely determined by its native original values. -/
theorem spinorH1Dirac_unique (T : s.SpinorH1 →L[ℂ] s.SpinorL2)
    (hT : ∀ ψ : s.SmoothSpinorH1,
      T (s.spinorH1Embedding ψ) = s.spinorL2Embedding (s.smoothSpinorH1Dirac ψ)) :
    T = s.spinorH1Dirac := by
  symm
  exact ContinuousLinearMap.fromCompletion_unique (s.smoothSpinorH1DiracBounded) T
    (fun ψ => (hT ψ).symm)

end Smoothability.TangentSpinLift

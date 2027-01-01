/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorIntegral
public import Smoothability.Topology.ComplexNativeSection
public import Mathlib.Analysis.InnerProductSpace.Completion

/-! # The Hilbert completion of original smooth spinors with their actual integral pairing

Only the section carrier receives a new L2 norm tag. The original spinor fibres,
selected smooth atlas, total-space topology and metric remain unchanged.
-/
public section
noncomputable section
open Bundle TauCeti MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance hilbertAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance hilbertSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance hilbertBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance hilbertVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance hilbertComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
local instance hilbertSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- A norm tag on the original native smooth-section carrier, for its actual L2 norm. -/
@[expose] def SmoothSpinorL2 : Type _ := ContMDiffSection I S ∞ s.spinorCore.Fiber

instance smoothSpinorL2AddCommGroup : AddCommGroup s.SmoothSpinorL2 :=
  inferInstanceAs (AddCommGroup (ContMDiffSection I S ∞ s.spinorCore.Fiber))

instance smoothSpinorL2ComplexModule : Module ℂ s.SmoothSpinorL2 :=
  inferInstanceAs (Module ℂ (ContMDiffSection I S ∞ s.spinorCore.Fiber))

/-- Forget the norm tag; this is the literal original smooth section. -/
@[expose] def toSpinorSection (ψ : s.SmoothSpinorL2) :
    ContMDiffSection I S ∞ s.spinorCore.Fiber := ψ

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- The pairing is the integral of the actual original Hermitian form and metric volume. -/
@[expose] def spinorL2Inner (ψ φ : s.SmoothSpinorL2) : ℂ :=
  ∫ x, s.spinorHermitianFiber x (s.toSpinorSection ψ x) (s.toSpinorSection φ x) ∂s.metricVolume

/-- The integral form supplies the positive definite pre-Hilbert structure. -/
instance smoothSpinorL2InnerCore : InnerProductSpace.Core ℂ s.SmoothSpinorL2 where
  inner := s.spinorL2Inner
  conj_inner_symm ψ φ := by
    change conj (∫ x, s.spinorHermitianFiber x _ _ ∂s.metricVolume) = _
    rw [← integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => (s.spinorHermitianFiber_symm x _ _).symm)
  re_inner_nonneg ψ := by
    change 0 ≤ RCLike.re (∫ x, s.spinorHermitianFiber x _ _ ∂s.metricVolume)
    rw [← integral_re (s.integrable_spinorHermitianFiber _ _
      (s.toSpinorSection ψ).contMDiff (s.toSpinorSection ψ).contMDiff)]
    apply integral_nonneg
    intro x
    by_cases hx : s.toSpinorSection ψ x = 0
    · simp [hx]
    · exact (s.spinorHermitianFiber_pos x _ hx).le
  add_left ψ φ χ := by
    change (∫ x, s.spinorHermitianFiber x
      (s.toSpinorSection ψ x + s.toSpinorSection φ x) (s.toSpinorSection χ x)
      ∂s.metricVolume) = _
    simp only [map_add, LinearMap.add_apply]
    exact integral_add
      (s.integrable_spinorHermitianFiber _ _
        (s.toSpinorSection ψ).contMDiff (s.toSpinorSection χ).contMDiff)
      (s.integrable_spinorHermitianFiber _ _
        (s.toSpinorSection φ).contMDiff (s.toSpinorSection χ).contMDiff)
  smul_left ψ φ z := by
    change (∫ x, s.spinorHermitianFiber x (z • s.toSpinorSection ψ x)
      (s.toSpinorSection φ x) ∂s.metricVolume) = _
    simp only [map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, smul_eq_mul]
    exact integral_const_mul _ _
  definite ψ hz := by
    have hzero := (s.integral_spinorHermitianFiber_self_eq_zero_iff _
      (s.toSpinorSection ψ).contMDiff).mp hz
    apply ContMDiffSection.ext
    exact fun x => congrFun hzero x

instance smoothSpinorL2NormedAddCommGroup : NormedAddCommGroup s.SmoothSpinorL2 :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

instance smoothSpinorL2InnerProductSpace : InnerProductSpace ℂ s.SmoothSpinorL2 :=
  InnerProductSpace.ofCore _

/-- Completion in the genuine integrated original Hermitian norm. -/
@[expose] def SpinorL2 : Type _ := UniformSpace.Completion s.SmoothSpinorL2

instance spinorL2NormedAddCommGroup : NormedAddCommGroup s.SpinorL2 :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion s.SmoothSpinorL2))
instance spinorL2InnerProductSpace : InnerProductSpace ℂ s.SpinorL2 :=
  inferInstanceAs (InnerProductSpace ℂ (UniformSpace.Completion s.SmoothSpinorL2))
instance spinorL2CompleteSpace : CompleteSpace s.SpinorL2 :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion s.SmoothSpinorL2))

/-- The original smooth sections enter their Hilbert completion isometrically. -/
@[expose] def spinorL2Embedding : s.SmoothSpinorL2 →ₗᵢ[ℂ] s.SpinorL2 :=
  UniformSpace.Completion.toComplₗᵢ

/-- No original smooth section is lost on passing to this completion. -/
theorem spinorL2Embedding_injective : Function.Injective s.spinorL2Embedding :=
  s.spinorL2Embedding.injective

/-- Actual smooth sections have dense image by the genuine completion construction. -/
theorem denseRange_spinorL2Embedding : DenseRange s.spinorL2Embedding :=
  UniformSpace.Completion.denseRange_coe

/-- The completed inner product is exactly the original geometric integral. -/
theorem inner_spinorL2Embedding (ψ φ : s.SmoothSpinorL2) :
    inner ℂ (s.spinorL2Embedding ψ) (s.spinorL2Embedding φ) =
      ∫ x, s.spinorHermitianFiber x (s.toSpinorSection ψ x) (s.toSpinorSection φ x)
        ∂s.metricVolume :=
  UniformSpace.Completion.inner_coe ψ φ

/-- The completed squared norm equals the real original self-pairing integral. -/
theorem norm_spinorL2Embedding_sq (ψ : s.SmoothSpinorL2) :
    ‖s.spinorL2Embedding ψ‖ ^ 2 =
      ∫ x, (s.spinorHermitianFiber x (s.toSpinorSection ψ x)
        (s.toSpinorSection ψ x)).re ∂s.metricVolume := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), s.inner_spinorL2Embedding]
  exact (integral_re (s.integrable_spinorHermitianFiber _ _
    (s.toSpinorSection ψ).contMDiff (s.toSpinorSection ψ).contMDiff)).symm

end Smoothability.TangentSpinLift

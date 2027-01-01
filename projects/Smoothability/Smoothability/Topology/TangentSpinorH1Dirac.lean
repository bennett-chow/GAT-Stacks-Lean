/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorH1

/-! # Boundedness of the original Dirac operator in intrinsic first-order energy -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance h1DiracAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance h1DiracSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance h1DiracBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance h1DiracVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance h1DiracComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
local instance h1DiracSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The actual Dirac output is an original native smooth section; its complex
linearity is derived from the accepted original smooth-section operator laws. -/
@[expose] def smoothSpinorH1Dirac : s.SmoothSpinorH1 →ₗ[ℂ] s.SmoothSpinorL2 where
  toFun ψ := ⟨s.spinorDirac (s.toH1SpinorSection ψ),
    s.contMDiff_spinorDirac _ (s.toH1SpinorSection ψ).contMDiff⟩
  map_add' ψ φ := by
    apply ContMDiffSection.ext
    intro x
    exact s.spinorDirac_add x _ _
      ((s.toH1SpinorSection ψ).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
      ((s.toH1SpinorSection φ).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
  map_smul' z ψ := by
    apply ContMDiffSection.ext
    intro x
    exact s.spinorDirac_complex_smul x _
      ((s.toH1SpinorSection ψ).contMDiff.mdifferentiable (by simp)).mdifferentiableAt z

/-- The native operator evaluates to the SAME original Dirac section pointwise. -/
theorem smoothSpinorH1Dirac_apply (ψ : s.SmoothSpinorH1) (x : M) :
    s.toSpinorSection (s.smoothSpinorH1Dirac ψ) x =
      s.spinorDirac (s.toH1SpinorSection ψ) x := rfl

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- Integrating the proved pointwise factor-four bound gives the actual norm estimate. -/
theorem norm_smoothSpinorH1Dirac_le (ψ : s.SmoothSpinorH1) :
    ‖s.smoothSpinorH1Dirac ψ‖ ≤ 2 * ‖ψ‖ := by
  have hd := s.norm_spinorL2Embedding_sq (s.smoothSpinorH1Dirac ψ)
  rw [s.spinorL2Embedding.norm_map] at hd
  have hψ := (s.toH1SpinorSection ψ).contMDiff
  have hD := s.contMDiff_spinorDirac _ hψ
  have hiD := (s.integrable_spinorHermitianFiber _ _ hD hD).re
  have hiG := (s.integrable_spinorGradientHermitian _ _ hψ hψ).re
  have hb : (∫ x, (s.spinorHermitianFiber x
      (s.spinorDirac (s.toH1SpinorSection ψ) x)
      (s.spinorDirac (s.toH1SpinorSection ψ) x)).re ∂s.metricVolume) ≤
      4 * ∫ x, (s.spinorGradientHermitian (s.toH1SpinorSection ψ)
        (s.toH1SpinorSection ψ) x).re ∂s.metricVolume := by
    rw [← integral_const_mul]
    exact integral_mono hiD (hiG.const_mul 4)
      (s.spinorDirac_energy_le_gradient (s.toH1SpinorSection ψ))
  have he := s.norm_smoothSpinorH1_sq ψ
  change ‖s.smoothSpinorH1Dirac ψ‖ ^ 2 =
    ∫ x, (s.spinorHermitianFiber x
      (s.spinorDirac (s.toH1SpinorSection ψ) x)
      (s.spinorDirac (s.toH1SpinorSection ψ) x)).re ∂s.metricVolume at hd
  rw [← hd] at hb
  nlinarith [norm_nonneg ψ, norm_nonneg (s.smoothSpinorH1Dirac ψ),
    sq_nonneg ‖s.smoothSpinorH1ToL2 ψ‖]

end Smoothability.TangentSpinLift

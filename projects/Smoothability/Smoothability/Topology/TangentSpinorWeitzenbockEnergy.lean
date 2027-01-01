/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorCurvatureBound
public import Smoothability.Topology.TangentSpinorRoughGreen
public import Smoothability.Topology.TangentSpinorGreen

/-! # Original integrated Dirac-square identity and gradient estimate -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)
local instance curvatureEnergyNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
local instance curvatureEnergySpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
local instance curvatureEnergyBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance curvatureEnergyVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance curvatureEnergySmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The full complex gradient pairing equals the original Dirac pairing
minus the actual curvature pairing, integrated against the SAME metric volume. -/
theorem integral_spinorGradientHermitian_eq_dirac_sub_curvature
    (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (φ y))) :
    (∫ x, s.spinorGradientHermitian ψ φ x ∂s.metricVolume) =
      (∫ x, s.spinorHermitianFiber x (s.spinorDirac ψ x) (s.spinorDirac φ x)
        ∂s.metricVolume) -
      ∫ x, s.spinorHermitianFiber x (ψ x) (s.spinCurvatureEndomorphism x (φ x))
        ∂s.metricVolume := by
  have hDφ := s.contMDiff_spinorDirac φ hφ
  have hDDφ := s.contMDiff_spinorDirac (s.spinorDirac φ) hDφ
  have hWφ := s.contMDiff_spinCurvatureEndomorphism.clm_bundle_apply hφ
  have hiDD := s.integrable_spinorHermitianFiber ψ _ hψ hDDφ
  have hiW := s.integrable_spinorHermitianFiber ψ _ hψ hWφ
  have hgreen := s.integral_spinorDirac_green ψ (s.spinorDirac φ) hψ hDφ
  change (∫ x, s.spinorHermitianFiber x (s.spinorDirac ψ x) (s.spinorDirac φ x)
    ∂s.metricVolume) = ∫ x, s.spinorHermitianFiber x (ψ x)
      (s.spinorDirac (s.spinorDirac φ) x) ∂s.metricVolume at hgreen
  rw [s.integral_spinorGradientHermitian_roughLaplacian ψ φ hψ hφ,
    hgreen, ← integral_sub hiDD hiW]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change s.spinorHermitianFiber x (ψ x) (s.spinorRoughLaplacian φ hφ x) =
      s.spinorHermitianFiber x (ψ x) (s.spinorDirac (s.spinorDirac φ) x) -
        s.spinorHermitianFiber x (ψ x) (s.spinCurvatureEndomorphism x (φ x))
    rw [s.spinorDirac_sq φ hφ x, map_add, add_sub_cancel_right]

/-- A single nonnegative curvature constant controls the whole original
native gradient energy for all smooth sections. -/
theorem exists_spinorGradient_energy_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : ∀ y, s.spinorCore.Fiber y,
      ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)) →
      (∫ x, (s.spinorGradientHermitian ψ ψ x).re ∂s.metricVolume) ≤
        (∫ x, (s.spinorHermitianFiber x (s.spinorDirac ψ x)
          (s.spinorDirac ψ x)).re ∂s.metricVolume) +
        C * ∫ x, (s.spinorHermitianFiber x (ψ x) (ψ x)).re ∂s.metricVolume := by
  obtain ⟨C, hC, hbound⟩ := s.exists_spinCurvatureEndomorphism_bound
  refine ⟨C, hC, fun ψ hψ => ?_⟩
  have hD := s.contMDiff_spinorDirac ψ hψ
  have hW := s.contMDiff_spinCurvatureEndomorphism.clm_bundle_apply hψ
  have hiG := s.integrable_spinorGradientHermitian ψ ψ hψ hψ
  have hiD := s.integrable_spinorHermitianFiber _ _ hD hD
  have hiW := s.integrable_spinorHermitianFiber ψ _ hψ hW
  have hiψ := s.integrable_spinorHermitianFiber ψ ψ hψ hψ
  have he := congrArg Complex.re
    (s.integral_spinorGradientHermitian_eq_dirac_sub_curvature ψ ψ hψ hψ)
  rw [Complex.sub_re] at he
  have hrG := integral_re hiG
  have hrD := integral_re hiD
  have hrW := integral_re hiW
  simp only [RCLike.re_eq_complex_re] at hrG hrD hrW
  rw [← hrG, ← hrD, ← hrW] at he
  have hb : -(∫ x, (s.spinorHermitianFiber x (ψ x)
        (s.spinCurvatureEndomorphism x (ψ x))).re ∂s.metricVolume) ≤
      C * ∫ x, (s.spinorHermitianFiber x (ψ x) (ψ x)).re ∂s.metricVolume := by
    rw [← integral_neg, ← integral_const_mul]
    exact integral_mono hiW.re.neg (hiψ.re.const_mul C) (fun x =>
      (neg_le_abs _).trans (hbound x (ψ x)))
  linarith

end Smoothability.TangentSpinLift

/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorConnectionDivergence
public import Smoothability.Topology.TangentMetricGlobalDivergence
public import Smoothability.Topology.TangentSpinorH1
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The actual smooth test representative for full original connection energy -/
public section
noncomputable section
open Bundle TauCeti TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance roughGreenAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance roughGreenSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance roughGreenBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance roughGreenVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance roughGreenSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The full original gradient pairing is represented by the genuinely smooth
rough Laplacian in the same original Hermitian pairing and metric volume. -/
theorem integral_spinorGradientHermitian_roughLaplacian
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M] (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (φ y))) :
    (∫ x, s.spinorGradientHermitian ψ φ x ∂s.metricVolume) =
      ∫ x, s.spinorHermitianFiber x (ψ x) (s.spinorRoughLaplacian φ hφ x)
        ∂s.metricVolume := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let f := s.spinorGradientHermitian ψ φ
  let g := fun x => s.spinorHermitianFiber x (ψ x) (s.spinorRoughLaplacian φ hφ x)
  have hf : Integrable f s.metricVolume := s.integrable_spinorGradientHermitian ψ φ hψ hφ
  have hg : Integrable g s.metricVolume := by
    have hc := s.contMDiff_spinorHermitianFiber _ _ hψ (s.contMDiff_spinorRoughLaplacian φ hφ)
    exact hc.continuous.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (s.spinConnection φ y)) := by
    rw [← contMDiffOn_univ]
    exact s.spinConnection_contMDiff.contMDiff.contMDiff (by simpa using hφ.contMDiffOn)
  have hL (L : ℂ →L[ℝ] ℝ) : L (∫ x, f x - g x ∂s.metricVolume) = 0 := by
    rw [← L.integral_comp_comm (φ := fun x => f x - g x) (hf.sub hg)]
    calc
      (∫ x, L (f x - g x) ∂s.metricVolume) =
          ∫ x, divergence I
            (fun y => s.spinorConnectionCurrentVector L y (ψ y) (s.spinConnection φ y)) x
            ∂s.metricVolume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x =>
          (s.divergence_spinorConnectionCurrentVector L x ψ φ hψ hφ).symm)
      _ = 0 := s.integral_divergence_eq_zero_of_compact
        (fun y => s.spinorConnectionCurrentVector L y (ψ y) (s.spinConnection φ y))
        (s.contMDiff_spinorConnectionCurrentVector L ψ hψ (s.spinConnection φ) hA)
  have hz : (∫ x, f x - g x ∂s.metricVolume) = 0 := by
    apply Complex.ext
    · exact hL Complex.reCLM
    · exact hL Complex.imCLM
  rw [integral_sub hf hg] at hz
  exact sub_eq_zero.mp hz

end Smoothability.TangentSpinLift

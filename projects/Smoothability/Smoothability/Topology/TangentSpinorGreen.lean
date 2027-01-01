/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentMetricGlobalDivergence
public import Smoothability.Topology.TangentSpinorCurrentDivergence
public import Smoothability.Topology.TangentSpinorDiracRegularity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Integrated Green identity for the original Dirac operator -/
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

local instance greenAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance greenSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance greenBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance greenVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance greenSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The same original Dirac operator is formally symmetric for the literal
original Hermitian pairing integrated against the same original metric volume. -/
theorem integral_spinorDirac_green
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M] (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (φ y))) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (∫ x, s.spinorHermitianFiber x (s.spinorDirac ψ x) (φ x) ∂riemannianVolume I M) =
      ∫ x, s.spinorHermitianFiber x (ψ x) (s.spinorDirac φ x) ∂riemannianVolume I M := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let μ := riemannianVolume I M
  let f := fun x => s.spinorHermitianFiber x (s.spinorDirac ψ x) (φ x)
  let g := fun x => s.spinorHermitianFiber x (ψ x) (s.spinorDirac φ x)
  have hf : Integrable f μ := by
    have hc := s.contMDiff_spinorHermitianFiber _ _ (s.contMDiff_spinorDirac ψ hψ) hφ
    exact hc.continuous.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hg : Integrable g μ := by
    have hc := s.contMDiff_spinorHermitianFiber _ _ hψ (s.contMDiff_spinorDirac φ hφ)
    exact hc.continuous.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hL (L : ℂ →L[ℝ] ℝ) : L (∫ x, f x - g x ∂μ) = 0 := by
    rw [← L.integral_comp_comm (φ := fun x => f x - g x) (hf.sub hg)]
    calc
      (∫ x, L (f x - g x) ∂μ) =
          ∫ x, divergence I (fun y => s.spinorCurrentVector L y (ψ y) (φ y)) x ∂μ := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x
        exact (s.divergence_spinorCurrentVector L x ψ φ hψ hφ).symm
      _ = 0 := s.integral_divergence_eq_zero_of_compact
        (fun y => s.spinorCurrentVector L y (ψ y) (φ y))
        (s.contMDiff_spinorCurrentVector L ψ φ hψ hφ)
  have hz : (∫ x, f x - g x ∂μ) = 0 := by
    apply Complex.ext
    · exact hL Complex.reCLM
    · exact hL Complex.imCLM
  rw [integral_sub hf hg] at hz
  exact sub_eq_zero.mp hz

end Smoothability.TangentSpinLift

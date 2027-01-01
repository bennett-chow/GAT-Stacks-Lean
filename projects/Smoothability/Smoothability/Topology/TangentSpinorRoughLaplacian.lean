/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorCodifferential

/-! # The rough Laplacian of the original metric spin connection -/
public section
noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance roughAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance roughSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance roughBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance roughVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance roughSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private theorem derivative_smooth (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (s.spinConnection ψ y)) := by
  rw [← contMDiffOn_univ]
  exact s.spinConnection_contMDiff.contMDiff.contMDiff (by simpa using hψ.contMDiffOn)

/-- The positive-sign rough Laplacian is the actual codifferential of the same
original spin connection, with genuine native smoothness of its input. -/
@[expose] def spinorRoughLaplacian (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) :
    ∀ y, s.spinorCore.Fiber y :=
  s.spinorCovectorCodifferential (s.spinConnection ψ) (by
    rw [← contMDiffOn_univ]
    exact s.spinConnection_contMDiff.contMDiff.contMDiff (by simpa using hψ.contMDiffOn))

/-- The actual second-order output is native smooth in the original bundle. -/
theorem contMDiff_spinorRoughLaplacian (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) :
    ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (s.spinorRoughLaplacian ψ hψ y)) :=
  s.contMDiff_spinorCovectorCodifferential (s.spinConnection ψ) (s.derivative_smooth ψ hψ)

/-- The genuine original local-frame formula contains the essential Levi-Civita term. -/
theorem spinorRoughLaplacian_inChart (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (a x : M) (hx : x ∈ s.smoothFrameLiftCover.cover a) :
    s.spinorRoughLaplacian ψ hψ x = -∑ i : Fin 4,
      (s.spinConnection
        (fun y => s.spinConnection ψ y (s.smoothFrameLiftCover.frameColumn a i y)) x
          (s.smoothFrameLiftCover.frameColumn a i x) -
        s.spinConnection ψ x (s.tangentMetricConnection (s.smoothFrameLiftCover.frameColumn a i) x
          (s.smoothFrameLiftCover.frameColumn a i x))) :=
  s.spinorCovectorCodifferential_inChart (s.spinConnection ψ) (s.derivative_smooth ψ hψ) a x hx

end Smoothability.TangentSpinLift

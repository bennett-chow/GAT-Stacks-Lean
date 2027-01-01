/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorCurvatureLocal
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
public import Smoothability.Topology.TangentFrameConnectionSmooth

/-! # Smooth original curvature endomorphisms on the genuine principal frame cover -/
public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (s : TangentSpinLift I M)
local instance spinCurvatureNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
local instance spinCurvatureSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
local instance spinCurvatureBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance spinCurvatureVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance spinCurvatureSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The actual curvature evaluated on two original local frame columns is a
native smooth endomorphism field on their genuine domain. The fibre norm is
the existing coordinate norm; the original Hermitian energy is not redefined. -/
theorem contMDiffOn_spinCurvature_frame_pair (a : M) (i j : Fin 4) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
      s.spinConnection_contMDiff
    ContMDiffOn I (I.prod 𝓘(ℝ, S →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (S →L[ℝ] S) y
        (s.spinConnection.curvatureTensorCLM y
          (s.smoothFrameLiftCover.frameColumn a i y)
          (s.smoothFrameLiftCover.frameColumn a j y))) (s.smoothFrameLiftCover.cover a) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
    s.spinConnection_contMDiff
  let _ : NormedAddCommGroup (S →L[ℝ] S) := inferInstance
  let _ : NormedSpace ℝ (S →L[ℝ] S) := inferInstance
  let _ : NormedAddCommGroup (F →L[ℝ] S →L[ℝ] S) := inferInstance
  let _ : NormedSpace ℝ (F →L[ℝ] S →L[ℝ] S) := inferInstance
  let _ : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] S →L[ℝ] S) := inferInstance
  let _ : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] S →L[ℝ] S) := inferInstance
  have hR : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] S →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] S →L[ℝ] S) y
        (s.spinConnection.curvatureTensorCLM y)) := s.spinConnection.contMDiff_curvatureTensorCLM
  exact (hR.contMDiffOn.clm_bundle_apply
    (s.smoothFrameLiftCover.contMDiffOn_frameColumn a i)).clm_bundle_apply
      (s.smoothFrameLiftCover.contMDiffOn_frameColumn a j)

end Smoothability.TangentSpinLift

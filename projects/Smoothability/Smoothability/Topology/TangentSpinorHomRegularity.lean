/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorHomDerivative
public import Smoothability.Topology.TangentFrameConnectionSmooth

/-! # Local smoothness of the corrected original spinor Hom derivative -/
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
local instance homRegularityAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance homRegularitySMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance homRegularityBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance homRegularityVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance homRegularitySmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- Evaluating the original corrected derivative on two actual smooth frame
columns is smooth on their genuine open domain, regardless of their extensions. -/
theorem contMDiffOn_spinConnectionHomAt_frame_pair
    (A : ∀ y, TangentSpace I y →L[ℝ] s.spinorCore.Fiber y)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (A y))) (a : M) (i j : Fin 4) :
    ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y
        (s.spinConnectionHomAt A y ((hA y).mdifferentiableAt (by simp))
          (s.smoothFrameLiftCover.frameColumn a j y)
          (s.smoothFrameLiftCover.frameColumn a i y))) (s.smoothFrameLiftCover.cover a) := by
  let c := s.smoothFrameLiftCover
  let U := c.cover a
  have hAj := hA.contMDiffOn.clm_bundle_apply (c.contMDiffOn_frameColumn a j)
  have hN := s.contMDiffOn_spinConnectionInChart_apply a U.isOpen (by rfl)
    (fun y => A y (c.frameColumn a j y)) hAj (c.frameColumn a i)
    (c.contMDiffOn_frameColumn a i)
  have hcor := hA.contMDiffOn.clm_bundle_apply (c.contMDiffOn_frameColumn_covariant_apply a i j)
  apply (hN.sub_section hcor).congr
  intro y hy
  congr 1
  rw [s.spinConnectionHomAt_apply A y _ (c.frameColumn a j)
    (((c.contMDiffOn_frameColumn a j).contMDiffAt (U.isOpen.mem_nhds hy)).mdifferentiableAt
      (by simp))]
  rw [s.spinConnection_eq_inChart a y hy _
    ((hAj.contMDiffAt (U.isOpen.mem_nhds hy)).mdifferentiableAt (by simp))]
  rfl

end Smoothability.TangentSpinLift

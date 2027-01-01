/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorGradient
public import Smoothability.LinearAlgebra.SpinorEnergyComparison

/-! # One original covariant frame derivative is controlled by the full gradient energy -/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff

namespace Smoothability.TangentSpinLift

open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance frameEnergyBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance frameEnergyVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance frameEnergyMem (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

/-- The original selected-chart norm of any one actual covariant frame
derivative is bounded by the original full gradient energy. This is pointwise
algebra of the already defined connection, with no differentiability premise. -/
theorem norm_spinorConnectionChart_covariant_frame_sq_le_gradient (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : ∀ y, s.spinorCore.Fiber y)
    (i : Fin 4) :
    ‖(s.spinorConnectionChart a).continuousLinearMapAt ℝ x
      (s.spinConnection ψ x (s.smoothFrameLiftCover.frameColumn a i x))‖ ^ 2 ≤
      (s.spinorGradientHermitian ψ ψ x).re := by
  let z := s.spinConnection ψ x (s.smoothFrameLiftCover.frameColumn a i x)
  have hform : spinorHermitian
      ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x z)
      ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x z) =
        s.spinorHermitianFiber x z z := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hx]
    exact s.spinorHermitianFiber_connectionChart a x hx z z
  have hnorm := norm_sq_le_spinorHermitian_self
    ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x z)
  rw [hform] at hnorm
  refine hnorm.trans ?_
  rw [s.spinorGradientHermitian_inChart a x hx ψ ψ, Complex.re_sum]
  dsimp only [z]
  apply Finset.single_le_sum (f := fun j : Fin 4 =>
    (s.spinorHermitianFiber x
      (s.spinConnection ψ x (s.smoothFrameLiftCover.frameColumn a j x))
      (s.spinConnection ψ x (s.smoothFrameLiftCover.frameColumn a j x))).re)
    _ (Finset.mem_univ i)
  intro j _
  by_cases hj : s.spinConnection ψ x (s.smoothFrameLiftCover.frameColumn a j x) = 0
  · simp [hj]
  · exact (s.spinorHermitianFiber_pos x _ hj).le

end Smoothability.TangentSpinLift

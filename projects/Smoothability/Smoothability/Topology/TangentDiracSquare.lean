/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracHessian
public import Smoothability.Topology.TangentCliffordBilinearContraction
public import Smoothability.Topology.TangentSpinorCurvatureLocal
import Mathlib.Tactic.Module

/-! # Original Dirac square as the rough Laplacian plus actual spin curvature -/
public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance diracSquareAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance diracSquareSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance diracSquareBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance diracSquareVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance diracSquareSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private theorem clifford_bilinear_contraction_chart (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] s.spinorCore.Fiber x) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      s.tangentCliffordFiber x (s.smoothFrameLiftCover.frameColumn a i x)
        (s.tangentCliffordFiber x (s.smoothFrameLiftCover.frameColumn a j x)
          (A (s.smoothFrameLiftCover.frameColumn a j x)
            (s.smoothFrameLiftCover.frameColumn a i x)))) =
    -(∑ i : Fin 4, A (s.smoothFrameLiftCover.frameColumn a i x)
        (s.smoothFrameLiftCover.frameColumn a i x)) +
      (1 / 2 : ℝ) • ∑ i : Fin 4, ∑ j : Fin 4,
        s.tangentCliffordFiber x (s.smoothFrameLiftCover.frameColumn a i x)
          (s.tangentCliffordFiber x (s.smoothFrameLiftCover.frameColumn a j x)
            (A (s.smoothFrameLiftCover.frameColumn a j x)
                (s.smoothFrameLiftCover.frameColumn a i x) -
              A (s.smoothFrameLiftCover.frameColumn a i x)
                (s.smoothFrameLiftCover.frameColumn a j x))) := by
  have h := s.tangentClifford_bilinear_contraction x
    (s.projectedFrameAt (s.smoothFrameLiftCover.localSection a ⟨x, hx⟩) x
      (s.smoothFrameLiftCover.localSection_proj a ⟨x, hx⟩)) A
  simpa only [s.smoothFrameLiftCover.frameColumn_on a _ x hx] using h

/-- The square of the actual original Dirac operator is the actual rough
Laplacian plus the original curvature contraction. The order is c_i after c_j
and the sign is positive for the pinned curvature convention. -/
theorem spinorDirac_sq_inChart [T2Space M] (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (a x : M) (hx : x ∈ s.smoothFrameLiftCover.cover a) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
      s.spinConnection_contMDiff
    s.spinorDirac (s.spinorDirac ψ) x = s.spinorRoughLaplacian ψ hψ x +
      (1 / 2 : ℝ) • ∑ i : Fin 4, ∑ j : Fin 4,
        s.tangentCliffordFiber x (s.smoothFrameLiftCover.frameColumn a i x)
          (s.tangentCliffordFiber x (s.smoothFrameLiftCover.frameColumn a j x)
            (s.spinConnection.curvatureTensor x (s.smoothFrameLiftCover.frameColumn a i x)
              (s.smoothFrameLiftCover.frameColumn a j x) (ψ x))) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
    s.spinConnection_contMDiff
  let c := s.smoothFrameLiftCover
  have hE (i : Fin 4) := ((c.contMDiffOn_frameColumn a i).contMDiffAt
    ((c.cover a).isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hD : s.spinorDirac (s.spinorDirac ψ) x = ∑ i : Fin 4, ∑ j : Fin 4,
      s.tangentCliffordFiber x (c.frameColumn a i x)
        (s.tangentCliffordFiber x (c.frameColumn a j x)
          (s.spinConnectionHessian ψ hψ x (c.frameColumn a j x) (c.frameColumn a i x))) := by
    rw [s.spinorDirac_inChart a x hx]
    apply Finset.sum_congr rfl
    intro i _
    rw [s.spinConnection_spinorDirac_inChart ψ hψ a x hx, map_sum]
  have hP : s.spinorRoughLaplacian ψ hψ x =
      -(∑ i : Fin 4, s.spinConnectionHessian ψ hψ x
        (c.frameColumn a i x) (c.frameColumn a i x)) := by
    rw [s.spinorRoughLaplacian_inChart ψ hψ a x hx]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (s.spinConnectionHessian_apply ψ hψ x (c.frameColumn a i) (hE i)
      (c.frameColumn a i x)).symm
  have hR (i j : Fin 4) :
      s.spinConnectionHessian ψ hψ x (c.frameColumn a j x) (c.frameColumn a i x) -
        s.spinConnectionHessian ψ hψ x (c.frameColumn a i x) (c.frameColumn a j x) =
      s.spinConnection.curvatureTensor x (c.frameColumn a i x) (c.frameColumn a j x) (ψ x) := by
    rw [s.spinConnectionHessian_antisymm ψ hψ x
      (c.frameColumn a i) (c.frameColumn a j) (hE i) (hE j)]
    exact s.spinConnection_curvatureOperator_eq_tensor ψ hψ x
      (c.frameColumn a i) (c.frameColumn a j) (hE i) (hE j)
  rw [hD, s.clifford_bilinear_contraction_chart a x hx
    (s.spinConnectionHessian ψ hψ x), ← hP]
  congr 1
  apply congrArg (fun z : s.spinorCore.Fiber x => (1 / 2 : ℝ) • z)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (s.tangentCliffordFiber x (c.frameColumn a i x))
    (congrArg (s.tangentCliffordFiber x (c.frameColumn a j x)) (hR i j))

end Smoothability.TangentSpinLift

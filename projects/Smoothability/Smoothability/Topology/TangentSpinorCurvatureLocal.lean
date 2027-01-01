/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorHessian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-! # Actual spin curvature on genuine local tangent fields -/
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
local instance curvatureLocalAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance curvatureLocalSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance curvatureLocalBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance curvatureLocalVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance curvatureLocalSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- Local differentiability of the actual tangent fields suffices to identify
the curvature operator with the pinned pointwise tensor. Only matching VALUES
of globally smooth field extensions are used; no globally smooth local frames are assumed. -/
theorem spinConnection_curvatureOperator_eq_tensor (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M)
    (X Y : ∀ y : M, TangentSpace I y)
    (hX : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (X y)) x)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (Y y)) x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
      s.spinConnection_contMDiff
    s.spinConnection.curvatureOperator X Y ψ x =
      s.spinConnection.curvatureTensor x (X x) (Y x) (ψ x) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
    s.spinConnection_contMDiff
  obtain ⟨X', hX', hXx⟩ := FiberBundle.exists_contMDiff_section_eq I F
    (V := TangentSpace I) (x := x) (X x)
  obtain ⟨Y', hY', hYx⟩ := FiberBundle.exists_contMDiff_section_eq I F
    (V := TangentSpace I) (x := x) (Y x)
  calc
    s.spinConnection.curvatureOperator X Y ψ x =
        s.spinConnectionHessian ψ hψ x (Y x) (X x) -
          s.spinConnectionHessian ψ hψ x (X x) (Y x) :=
      (s.spinConnectionHessian_antisymm ψ hψ x X Y hX hY).symm
    _ = s.spinConnectionHessian ψ hψ x (Y' x) (X' x) -
          s.spinConnectionHessian ψ hψ x (X' x) (Y' x) := by rw [hXx, hYx]
    _ = s.spinConnection.curvatureOperator X' Y' ψ x :=
      s.spinConnectionHessian_antisymm ψ hψ x X' Y'
        ((hX' x).mdifferentiableAt (by simp)) ((hY' x).mdifferentiableAt (by simp))
    _ = s.spinConnection.curvatureTensor x (X x) (Y x) (ψ x) := by
      rw [← s.spinConnection.curvatureTensor_apply x hX' hY' hψ, hXx, hYx]

end Smoothability.TangentSpinLift

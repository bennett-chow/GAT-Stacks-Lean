/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorRoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic

/-! # The original corrected spinor Hessian and its actual curvature antisymmetry -/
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
local instance hessianAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance hessianSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance hessianBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance hessianVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance hessianSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The actual covariant Hessian is the corrected Hom derivative of the SAME
spin connection. Its first argument is the covector slot, its second the direction. -/
@[expose] def spinConnectionHessian (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] s.spinorCore.Fiber x :=
  s.spinConnectionHomAt (s.spinConnection ψ) x (by
    have hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] S)) ∞
        (fun y => TotalSpace.mk' (F →L[ℝ] S) y (s.spinConnection ψ y)) := by
      rw [← contMDiffOn_univ]
      exact s.spinConnection_contMDiff.contMDiff.contMDiff (by simpa using hψ.contMDiffOn)
    exact (hA x).mdifferentiableAt (by simp))

/-- Any genuinely differentiable local tangent field computes this same Hessian. -/
theorem spinConnectionHessian_apply (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (Y y)) x) (v : TangentSpace I x) :
    s.spinConnectionHessian ψ hψ x (Y x) v =
      s.spinConnection (fun y => s.spinConnection ψ y (Y y)) x v -
        s.spinConnection ψ x (s.tangentMetricConnection Y x v) :=
  s.spinConnectionHomAt_apply (s.spinConnection ψ) x _ Y hY v

/-- With the pinned curvature convention, the antisymmetric Hessian is the
actual original curvature operator. Only LOCAL differentiability of X,Y is needed. -/
theorem spinConnectionHessian_antisymm (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M)
    (X Y : ∀ y : M, TangentSpace I y)
    (hX : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (X y)) x)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (Y y)) x) :
    s.spinConnectionHessian ψ hψ x (Y x) (X x) -
      s.spinConnectionHessian ψ hψ x (X x) (Y x) =
      s.spinConnection.curvatureOperator X Y ψ x := by
  rw [s.spinConnectionHessian_apply ψ hψ x Y hY,
    s.spinConnectionHessian_apply ψ hψ x X hX,
    CovariantDerivative.curvatureOperator_apply,
    ← s.tangentMetricConnection_torsion_free x X Y hX hY, map_sub]
  abel

end Smoothability.TangentSpinLift

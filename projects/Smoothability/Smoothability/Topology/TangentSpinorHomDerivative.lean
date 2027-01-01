/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorHomTensorial

/-! # The actual corrected derivative of an original spinor-valued covector -/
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
local instance homDerivativeAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance homDerivativeSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance homDerivativeBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance homDerivativeVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance homDerivativeSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The original covector argument comes first and the differentiation direction
second. Actual tensoriality derives dependence on the value of the vector field. -/
@[expose] def spinConnectionHomAt
    (A : ∀ y, TangentSpace I y →L[ℝ] s.spinorCore.Fiber y) (x : M)
    (hA : MDifferentiableAt I (I.prod 𝓘(ℝ, F →L[ℝ] S))
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (A y)) x) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] s.spinorCore.Fiber x := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  exact TensorialAt.mkHom
    (fun Y => s.spinConnection (fun y => A y (Y y)) x -
      (A x).comp (s.tangentMetricConnection Y x)) x
    (s.spinConnection_hom_apply_tensorial A x hA)

/-- Every genuinely differentiable original vector field computes this SAME
bilinear derivative, with the actual Levi-Civita correction retained. -/
theorem spinConnectionHomAt_apply
    (A : ∀ y, TangentSpace I y →L[ℝ] s.spinorCore.Fiber y) (x : M)
    (hA : MDifferentiableAt I (I.prod 𝓘(ℝ, F →L[ℝ] S))
      (fun y => TotalSpace.mk' (F →L[ℝ] S) y (A y)) x)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (Y y)) x) (v : TangentSpace I x) :
    s.spinConnectionHomAt A x hA (Y x) v =
      s.spinConnection (fun y => A y (Y y)) x v - A x (s.tangentMetricConnection Y x v) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  have h := TensorialAt.mkHom_apply (s.spinConnection_hom_apply_tensorial A x hA) hY
  exact congrArg (fun L : TangentSpace I x →L[ℝ] s.spinorCore.Fiber x => L v) h

end Smoothability.TangentSpinLift

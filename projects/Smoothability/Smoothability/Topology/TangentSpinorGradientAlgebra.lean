/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorGradient

/-! # Sesquilinearity of the actual derivative pairing on differentiable sections -/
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

local instance gradientAlgebraAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance gradientAlgebraSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance gradientAlgebraBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance gradientAlgebraVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance gradientAlgebraSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- Additivity is derived from the actual connection on differentiable sections. -/
theorem spinorGradientHermitian_add_left (ψ φ χ : ∀ y, s.spinorCore.Fiber y) (x : M)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (φ y)) x) :
    s.spinorGradientHermitian (fun y => ψ y + φ y) χ x =
      s.spinorGradientHermitian ψ χ x + s.spinorGradientHermitian φ χ x := by
  have h := s.spinConnection.isCovariantDerivativeOnUniv.add hψ hφ
  change s.spinConnection (fun y => ψ y + φ y) x =
    s.spinConnection ψ x + s.spinConnection φ x at h
  have hx := s.smoothFrameLiftCover.mem_cover x
  rw [s.spinorGradientHermitian_inChart x x hx _ χ,
    s.spinorGradientHermitian_inChart x x hx ψ χ,
    s.spinorGradientHermitian_inChart x x hx φ χ, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h, add_apply, map_add, LinearMap.add_apply]

/-- Constant complex scaling is conjugated in the first slot, with native
regularity required before applying connection linearity. -/
theorem spinorGradientHermitian_smul_left (ψ φ : ∀ y, s.spinorCore.Fiber y) (x : M)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x) (z : ℂ) :
    s.spinorGradientHermitian (fun y => z • ψ y) φ x =
      star z * s.spinorGradientHermitian ψ φ x := by
  have hx := s.smoothFrameLiftCover.mem_cover x
  rw [s.spinorGradientHermitian_inChart x x hx _ φ,
    s.spinorGradientHermitian_inChart x x hx ψ φ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [s.spinConnection_complex_smul x ψ hψ z, map_smulₛₗ, LinearMap.smul_apply]
  rfl

end Smoothability.TangentSpinLift

/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorQuaternionicEnergy
public import Smoothability.Topology.TangentSpinorH1Completion
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # Quaternionic isometries of the original native L2 and intrinsic H1 norms -/
public section
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (s : TangentSpinLift I M)
local instance quaternionicHilbertAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance quaternionicHilbertSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance quaternionicHilbertBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance quaternionicHilbertVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance quaternionicHilbertComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
local instance quaternionicHilbertSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The same native quaternionic map conjugates the exact original L2 integral. -/
theorem spinorL2Inner_quaternionic (ψ φ : s.SmoothSpinorL2) :
    s.spinorL2Inner (id (α := s.SmoothSpinorL2) (s.nativeSpinorQuaternionic (s.toSpinorSection ψ)))
      (id (α := s.SmoothSpinorL2) (s.nativeSpinorQuaternionic (s.toSpinorSection φ))) =
      star (s.spinorL2Inner ψ φ) := by
  change (∫ x, s.spinorHermitianFiber x (s.spinorQuaternionicFiber x (s.toSpinorSection ψ x))
      (s.spinorQuaternionicFiber x (s.toSpinorSection φ x)) ∂s.metricVolume) =
    conj (∫ x, s.spinorHermitianFiber x (s.toSpinorSection ψ x)
      (s.toSpinorSection φ x) ∂s.metricVolume)
  rw [← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => s.spinorHermitianFiber_quaternionic x _ _)

/-- The original symmetry is a conjugate-linear isometry for the genuine L2 norm. -/
@[expose] def smoothSpinorL2Quaternionic :
    s.SmoothSpinorL2 →ₛₗᵢ[starRingEnd ℂ] s.SmoothSpinorL2 where
  toLinearMap := {
    toFun := fun ψ => id (α := s.SmoothSpinorL2)
      (s.nativeSpinorQuaternionic (s.toSpinorSection ψ))
    map_add' := fun ψ φ => s.nativeSpinorQuaternionic.map_add ψ φ
    map_smul' := fun z ψ => s.nativeSpinorQuaternionic.map_smulₛₗ z ψ }
  norm_map' (ψ : s.SmoothSpinorL2) := by
    have hsq : ‖id (α := s.SmoothSpinorL2) (s.nativeSpinorQuaternionic (s.toSpinorSection ψ))‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      change (s.spinorL2Inner
        (id (α := s.SmoothSpinorL2) (s.nativeSpinorQuaternionic (s.toSpinorSection ψ)))
        (id (α := s.SmoothSpinorL2) (s.nativeSpinorQuaternionic (s.toSpinorSection ψ)))).re =
        (s.spinorL2Inner ψ ψ).re
      rw [s.spinorL2Inner_quaternionic]
      rfl
    change ‖id (α := s.SmoothSpinorL2) (s.nativeSpinorQuaternionic (s.toSpinorSection ψ))‖ = ‖ψ‖
    nlinarith [norm_nonneg ψ,
      norm_nonneg (id (α := s.SmoothSpinorL2) (s.nativeSpinorQuaternionic (s.toSpinorSection ψ)))]

/-- Parallelness of the original symmetry preserves the full intrinsic energy
pairing up to complex conjugation, not just the zero-order term. -/
theorem spinorH1Inner_quaternionic (ψ φ : s.SmoothSpinorH1) :
    s.spinorH1Inner
      (id (α := s.SmoothSpinorH1) (s.nativeSpinorQuaternionic (s.toH1SpinorSection ψ)))
      (id (α := s.SmoothSpinorH1) (s.nativeSpinorQuaternionic (s.toH1SpinorSection φ))) =
      star (s.spinorH1Inner ψ φ) := by
  change s.spinorL2Inner
      (id (α := s.SmoothSpinorL2) (s.nativeSpinorQuaternionic (s.toH1SpinorSection ψ)))
      (id (α := s.SmoothSpinorL2) (s.nativeSpinorQuaternionic (s.toH1SpinorSection φ))) +
      (∫ x, s.spinorGradientHermitian
        (fun y => s.spinorQuaternionicFiber y (s.toH1SpinorSection ψ y))
        (fun y => s.spinorQuaternionicFiber y (s.toH1SpinorSection φ y)) x ∂s.metricVolume) =
    star (s.spinorL2Inner (s.smoothSpinorH1ToL2 ψ) (s.smoothSpinorH1ToL2 φ) +
      ∫ x, s.spinorGradientHermitian (s.toH1SpinorSection ψ) (s.toH1SpinorSection φ) x
        ∂s.metricVolume)
  rw [star_add]
  congr 1
  · exact s.spinorL2Inner_quaternionic (s.smoothSpinorH1ToL2 ψ) (s.smoothSpinorH1ToL2 φ)
  · change _ = conj (∫ x, s.spinorGradientHermitian
      (s.toH1SpinorSection ψ) (s.toH1SpinorSection φ) x ∂s.metricVolume)
    rw [← integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => s.spinorGradientHermitian_quaternionic _ _ x
      (((s.toH1SpinorSection ψ).contMDiff x).mdifferentiableAt (by simp))
      (((s.toH1SpinorSection φ).contMDiff x).mdifferentiableAt (by simp)))

/-- The same symmetry is isometric for the full original H1 energy norm. -/
@[expose] def smoothSpinorH1Quaternionic :
    s.SmoothSpinorH1 →ₛₗᵢ[starRingEnd ℂ] s.SmoothSpinorH1 where
  toLinearMap := {
    toFun := fun ψ => id (α := s.SmoothSpinorH1)
      (s.nativeSpinorQuaternionic (s.toH1SpinorSection ψ))
    map_add' := fun ψ φ => s.nativeSpinorQuaternionic.map_add ψ φ
    map_smul' := fun z ψ => s.nativeSpinorQuaternionic.map_smulₛₗ z ψ }
  norm_map' (ψ : s.SmoothSpinorH1) := by
    have hsq :
        ‖id (α := s.SmoothSpinorH1) (s.nativeSpinorQuaternionic (s.toH1SpinorSection ψ))‖ ^ 2 =
          ‖ψ‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      change (s.spinorH1Inner
        (id (α := s.SmoothSpinorH1) (s.nativeSpinorQuaternionic (s.toH1SpinorSection ψ)))
        (id (α := s.SmoothSpinorH1) (s.nativeSpinorQuaternionic (s.toH1SpinorSection ψ)))).re =
        (s.spinorH1Inner ψ ψ).re
      rw [s.spinorH1Inner_quaternionic]
      rfl
    change ‖id (α := s.SmoothSpinorH1) (s.nativeSpinorQuaternionic (s.toH1SpinorSection ψ))‖ = ‖ψ‖
    nlinarith [norm_nonneg ψ,
      norm_nonneg (id (α := s.SmoothSpinorH1) (s.nativeSpinorQuaternionic (s.toH1SpinorSection ψ)))]

end Smoothability.TangentSpinLift

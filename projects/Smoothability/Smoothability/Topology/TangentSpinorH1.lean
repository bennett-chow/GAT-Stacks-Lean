/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorGradientAlgebra
public import Smoothability.Topology.TangentSpinorL2

/-! # Intrinsic first Sobolev energy on original smooth spinors -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance h1Add (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance h1SMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance h1Bundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance h1Vector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance h1ComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
local instance h1Smooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- A fresh energy norm tag on the same original native smooth sections. -/
@[expose] def SmoothSpinorH1 : Type _ := ContMDiffSection I S ∞ s.spinorCore.Fiber
instance smoothSpinorH1AddCommGroup : AddCommGroup s.SmoothSpinorH1 :=
  inferInstanceAs (AddCommGroup (ContMDiffSection I S ∞ s.spinorCore.Fiber))
instance smoothSpinorH1ComplexModule : Module ℂ s.SmoothSpinorH1 :=
  inferInstanceAs (Module ℂ (ContMDiffSection I S ∞ s.spinorCore.Fiber))

/-- The literal original section underlying the intrinsic energy norm tag. -/
@[expose] def toH1SpinorSection (ψ : s.SmoothSpinorH1) :
    ContMDiffSection I S ∞ s.spinorCore.Fiber := ψ

/-- The identity on original smooth sections, before proving its norm bound. -/
@[expose] def smoothSpinorH1ToL2 : s.SmoothSpinorH1 →ₗ[ℂ] s.SmoothSpinorL2 where
  toFun ψ := s.toH1SpinorSection ψ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- The intrinsic gradient pairing is integrable for actual native smooth sections. -/
theorem integrable_spinorGradientHermitian (ψ φ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (φ y))) :
    Integrable (s.spinorGradientHermitian ψ φ) s.metricVolume :=
  (s.contMDiff_spinorGradientHermitian ψ φ hψ hφ).continuous.integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact

/-- The energy combines the existing original L2 pairing with the full original
connection pairing, integrated against the same metric volume. -/
@[expose] def spinorH1Inner (ψ φ : s.SmoothSpinorH1) : ℂ :=
  inner ℂ (s.smoothSpinorH1ToL2 ψ) (s.smoothSpinorH1ToL2 φ) +
    ∫ x, s.spinorGradientHermitian (s.toH1SpinorSection ψ) (s.toH1SpinorSection φ) x
      ∂s.metricVolume

/-- The gradient contribution to the self-energy is nonnegative. -/
theorem integral_spinorGradientHermitian_nonneg (ψ : s.SmoothSpinorH1) :
    0 ≤ (∫ x, s.spinorGradientHermitian (s.toH1SpinorSection ψ)
      (s.toH1SpinorSection ψ) x ∂s.metricVolume).re := by
  change 0 ≤ RCLike.re (∫ x, s.spinorGradientHermitian _ _ x ∂s.metricVolume)
  rw [← integral_re (s.integrable_spinorGradientHermitian _ _
    (s.toH1SpinorSection ψ).contMDiff (s.toH1SpinorSection ψ).contMDiff)]
  exact integral_nonneg (s.spinorGradientHermitian_nonneg _)

/-- The actual integrated connection energy supplies a positive definite inner product. -/
instance smoothSpinorH1InnerCore : InnerProductSpace.Core ℂ s.SmoothSpinorH1 where
  inner := s.spinorH1Inner
  conj_inner_symm ψ φ := by
    change conj (inner ℂ (s.smoothSpinorH1ToL2 φ) (s.smoothSpinorH1ToL2 ψ) + _) = _
    rw [map_add, inner_conj_symm, ← integral_conj]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x =>
      (s.spinorGradientHermitian_symm (s.toH1SpinorSection ψ) (s.toH1SpinorSection φ) x).symm)
  re_inner_nonneg ψ := by
    change 0 ≤ RCLike.re (inner ℂ (s.smoothSpinorH1ToL2 ψ) (s.smoothSpinorH1ToL2 ψ) + _)
    rw [map_add]
    exact add_nonneg (inner_self_nonneg) (s.integral_spinorGradientHermitian_nonneg ψ)
  add_left ψ φ χ := by
    change inner ℂ (s.smoothSpinorH1ToL2 (ψ + φ)) (s.smoothSpinorH1ToL2 χ) + _ = _
    rw [map_add, inner_add_left]
    have he : (∫ x, s.spinorGradientHermitian (s.toH1SpinorSection (ψ + φ))
        (s.toH1SpinorSection χ) x ∂s.metricVolume) =
        (∫ x, s.spinorGradientHermitian (s.toH1SpinorSection ψ)
          (s.toH1SpinorSection χ) x ∂s.metricVolume) +
        ∫ x, s.spinorGradientHermitian (s.toH1SpinorSection φ)
          (s.toH1SpinorSection χ) x ∂s.metricVolume := by
      change (∫ x, s.spinorGradientHermitian
        (fun y => s.toH1SpinorSection ψ y + s.toH1SpinorSection φ y)
        (s.toH1SpinorSection χ) x ∂s.metricVolume) = _
      simp_rw [s.spinorGradientHermitian_add_left _ _ _ _
        ((s.toH1SpinorSection ψ).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
        ((s.toH1SpinorSection φ).contMDiff.mdifferentiable (by simp)).mdifferentiableAt]
      exact integral_add
        (s.integrable_spinorGradientHermitian _ _
          (s.toH1SpinorSection ψ).contMDiff (s.toH1SpinorSection χ).contMDiff)
        (s.integrable_spinorGradientHermitian _ _
          (s.toH1SpinorSection φ).contMDiff (s.toH1SpinorSection χ).contMDiff)
    rw [he]
    change _ = (_ + _) + (_ + _)
    ring
  smul_left ψ φ z := by
    change inner ℂ (s.smoothSpinorH1ToL2 (z • ψ)) (s.smoothSpinorH1ToL2 φ) + _ = _
    rw [map_smul, inner_smul_left]
    have he : (∫ x, s.spinorGradientHermitian (s.toH1SpinorSection (z • ψ))
        (s.toH1SpinorSection φ) x ∂s.metricVolume) =
        conj z * ∫ x, s.spinorGradientHermitian (s.toH1SpinorSection ψ)
          (s.toH1SpinorSection φ) x ∂s.metricVolume := by
      change (∫ x, s.spinorGradientHermitian (fun y => z • s.toH1SpinorSection ψ y)
        (s.toH1SpinorSection φ) x ∂s.metricVolume) = _
      simp_rw [s.spinorGradientHermitian_smul_left _ _ _
        ((s.toH1SpinorSection ψ).contMDiff.mdifferentiable (by simp)).mdifferentiableAt]
      exact integral_const_mul _ _
    rw [he]
    exact (mul_add _ _ _).symm
  definite ψ hz := by
    have hn := s.integral_spinorGradientHermitian_nonneg ψ
    have hzero : inner ℂ (s.smoothSpinorH1ToL2 ψ) (s.smoothSpinorH1ToL2 ψ) = 0 := by
      apply inner_self_eq_zero.mpr
      apply norm_eq_zero.mp
      have he := congrArg Complex.re hz
      change (inner ℂ (s.smoothSpinorH1ToL2 ψ) (s.smoothSpinorH1ToL2 ψ) + _).re = 0 at he
      have hnorm := norm_sq_eq_re_inner (𝕜 := ℂ) (s.smoothSpinorH1ToL2 ψ)
      change ‖s.smoothSpinorH1ToL2 ψ‖ ^ 2 =
        (inner ℂ (s.smoothSpinorH1ToL2 ψ) (s.smoothSpinorH1ToL2 ψ)).re at hnorm
      rw [Complex.add_re, ← hnorm] at he
      nlinarith [sq_nonneg ‖s.smoothSpinorH1ToL2 ψ‖]
    exact (inner_self_eq_zero.mp hzero : s.smoothSpinorH1ToL2 ψ = 0)

instance smoothSpinorH1NormedAddCommGroup : NormedAddCommGroup s.SmoothSpinorH1 :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
instance smoothSpinorH1InnerProductSpace : InnerProductSpace ℂ s.SmoothSpinorH1 :=
  InnerProductSpace.ofCore _

/-- The norm is exactly the original L2 self-energy plus the full original derivative energy. -/
theorem norm_smoothSpinorH1_sq (ψ : s.SmoothSpinorH1) :
    ‖ψ‖ ^ 2 = ‖s.smoothSpinorH1ToL2 ψ‖ ^ 2 +
      ∫ x, (s.spinorGradientHermitian (s.toH1SpinorSection ψ)
        (s.toH1SpinorSection ψ) x).re ∂s.metricVolume := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (s.spinorH1Inner ψ ψ).re = _
  have hnorm := norm_sq_eq_re_inner (𝕜 := ℂ) (s.smoothSpinorH1ToL2 ψ)
  change ‖s.smoothSpinorH1ToL2 ψ‖ ^ 2 =
    (inner ℂ (s.smoothSpinorH1ToL2 ψ) (s.smoothSpinorH1ToL2 ψ)).re at hnorm
  rw [spinorH1Inner, Complex.add_re, ← hnorm]
  congr 1
  exact (integral_re (s.integrable_spinorGradientHermitian _ _
    (s.toH1SpinorSection ψ).contMDiff (s.toH1SpinorSection ψ).contMDiff)).symm

/-- The actual identity on smooth sections is contractive from intrinsic H1 to L2. -/
theorem norm_smoothSpinorH1ToL2_le (ψ : s.SmoothSpinorH1) :
    ‖s.smoothSpinorH1ToL2 ψ‖ ≤ ‖ψ‖ := by
  have he := s.norm_smoothSpinorH1_sq ψ
  have hn : 0 ≤ ∫ x, (s.spinorGradientHermitian (s.toH1SpinorSection ψ)
      (s.toH1SpinorSection ψ) x).re ∂s.metricVolume :=
    integral_nonneg (s.spinorGradientHermitian_nonneg (s.toH1SpinorSection ψ))
  nlinarith [norm_nonneg ψ, norm_nonneg (s.smoothSpinorH1ToL2 ψ)]

end Smoothability.TangentSpinLift

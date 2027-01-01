/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSpinQuaternionicHermitian
public import Smoothability.Topology.TangentSpinorGradient
public import Smoothability.Topology.ComplexNativeSection

/-! # Original quaternionic symmetry on native sections and full connection energy -/
public section
noncomputable section
open Bundle
open scoped Manifold ContDiff Topology ComplexConjugate
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance quaternionicEnergyAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance quaternionicEnergySMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance quaternionicEnergyBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance quaternionicEnergyVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance quaternionicEnergyComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
local instance quaternionicEnergySmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The same original fibre symmetry conjugates the literal Hermitian pairing. -/
theorem spinorHermitianFiber_quaternionic (x : M) (ψ φ : s.spinorCore.Fiber x) :
    s.spinorHermitianFiber x (s.spinorQuaternionicFiber x ψ) (s.spinorQuaternionicFiber x φ) =
      star (s.spinorHermitianFiber x ψ φ) :=
  PositiveCliffordQuaternionic.spinorHermitian_quaternionic ψ φ

/-- The original globally smooth bundle map induces a conjugate-linear map on
the SAME native smooth-section carrier, with no new fibre norm or topology. -/
@[expose] def nativeSpinorQuaternionic :
    ContMDiffSection I S ∞ s.spinorCore.Fiber →ₛₗ[starRingEnd ℂ]
      ContMDiffSection I S ∞ s.spinorCore.Fiber where
  toFun ψ := ⟨fun x => s.spinorQuaternionicFiber x (ψ x),
    s.contMDiff_spinorQuaternionic.comp ψ.contMDiff⟩
  map_add' ψ φ := by
    apply ContMDiffSection.ext
    intro x
    exact (s.spinorQuaternionicFiber x).map_add (ψ x) (φ x)
  map_smul' z ψ := by
    apply ContMDiffSection.ext
    intro x
    exact (s.spinorQuaternionicFiber x).map_smulₛₗ z (ψ x)

/-- The native map acts by the actual original fibre symmetry at each point. -/
theorem nativeSpinorQuaternionic_apply (ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber) (x : M) :
    s.nativeSpinorQuaternionic ψ x = s.spinorQuaternionicFiber x (ψ x) := rfl

/-- The original negative square persists on the same native section carrier. -/
theorem nativeSpinorQuaternionic_sq (ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber) :
    s.nativeSpinorQuaternionic (s.nativeSpinorQuaternionic ψ) = -ψ := by
  apply ContMDiffSection.ext
  exact fun x => s.spinorQuaternionicFiber_sq x (ψ x)

/-- Parallelness of the actual quaternionic map conjugates the FULL original
gradient pairing, with both native differentiability hypotheses retained. -/
theorem spinorGradientHermitian_quaternionic (ψ φ : ∀ y, s.spinorCore.Fiber y) (x : M)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (φ y)) x) :
    s.spinorGradientHermitian (fun y => s.spinorQuaternionicFiber y (ψ y))
      (fun y => s.spinorQuaternionicFiber y (φ y)) x =
      star (s.spinorGradientHermitian ψ φ x) := by
  rw [s.spinorGradientHermitian_inChart x x (s.smoothFrameLiftCover.mem_cover x),
    s.spinorGradientHermitian_inChart x x (s.smoothFrameLiftCover.mem_cover x), star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [s.spinConnection_quaternionic x ψ hψ, s.spinConnection_quaternionic x φ hφ,
    s.spinorHermitianFiber_quaternionic]

end Smoothability.TangentSpinLift

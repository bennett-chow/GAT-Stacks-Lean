/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSpinChiralHermitian
public import Smoothability.Topology.TangentSpinConnectionChirality
public import Smoothability.Topology.TangentSpinorH1Completion

/-! # Canonical original native chiral projections and full energy splitting -/
public section
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance nativeChiralAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance nativeChiralSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance nativeChiralBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance nativeChiralVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance nativeChiralComplex : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
local instance nativeChiralSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance nativeChiralPositiveBundle : FiberBundle E(1) (s.chiralSpinorCore 1).Fiber :=
  s.chiralSpinorSmoothAtlas 1
local instance nativeChiralNegativeBundle : FiberBundle E(-1) (s.chiralSpinorCore (-1)).Fiber :=
  s.chiralSpinorSmoothAtlas (-1)

/-- The actual positive projection followed by the actual inclusion, on the
original native section carrier. Smoothness comes from the proved bundle maps. -/
@[expose] def nativeSpinorPositive :
    ContMDiffSection I S ∞ s.spinorCore.Fiber →ₗ[ℂ]
      ContMDiffSection I S ∞ s.spinorCore.Fiber where
  toFun ψ := ⟨fun x => (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨x, ψ x⟩)).2,
    (s.contMDiff_positiveSpinorInclusion.comp s.contMDiff_positiveSpinorProjection).comp
      ψ.contMDiff⟩
  map_add' ψ φ := by
    apply ContMDiffSection.ext
    intro x
    exact congrArg Subtype.val (positiveChiralProjection.map_add (ψ x) (φ x))
  map_smul' z ψ := by
    apply ContMDiffSection.ext
    intro x
    exact congrArg Subtype.val (positiveChiralProjection.map_smul z (ψ x))

/-- The same original negative projection and inclusion on native sections. -/
@[expose] def nativeSpinorNegative :
    ContMDiffSection I S ∞ s.spinorCore.Fiber →ₗ[ℂ]
      ContMDiffSection I S ∞ s.spinorCore.Fiber where
  toFun ψ := ⟨fun x => (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨x, ψ x⟩)).2,
    (s.contMDiff_negativeSpinorInclusion.comp s.contMDiff_negativeSpinorProjection).comp
      ψ.contMDiff⟩
  map_add' ψ φ := by
    apply ContMDiffSection.ext
    intro x
    exact congrArg Subtype.val (negativeChiralProjection.map_add (ψ x) (φ x))
  map_smul' z ψ := by
    apply ContMDiffSection.ext
    intro x
    exact congrArg Subtype.val (negativeChiralProjection.map_smul z (ψ x))

/-- The native splitting reconstructs the exact original section. -/
theorem nativeSpinorPositive_add_negative (ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber) :
    s.nativeSpinorPositive ψ + s.nativeSpinorNegative ψ = ψ := by
  apply ContMDiffSection.ext
  exact fun x => chiralProjections_add (ψ x)

/-- Positive projection is idempotent on the original native carrier. -/
theorem nativeSpinorPositive_idem (ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber) :
    s.nativeSpinorPositive (s.nativeSpinorPositive ψ) = s.nativeSpinorPositive ψ := by
  apply ContMDiffSection.ext
  exact fun x => congrArg Subtype.val
    (positiveChiralProjection_self (positiveChiralProjection (ψ x)))

/-- Negative projection is idempotent on the original native carrier. -/
theorem nativeSpinorNegative_idem (ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber) :
    s.nativeSpinorNegative (s.nativeSpinorNegative ψ) = s.nativeSpinorNegative ψ := by
  apply ContMDiffSection.ext
  exact fun x => congrArg Subtype.val
    (negativeChiralProjection_self (negativeChiralProjection (ψ x)))

/-- Opposite native projections vanish on the original fibres. -/
theorem nativeSpinorPositive_negative (ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber) :
    s.nativeSpinorPositive (s.nativeSpinorNegative ψ) = 0 := by
  apply ContMDiffSection.ext
  exact fun x => congrArg Subtype.val
    (positiveChiralProjection_negative (negativeChiralProjection (ψ x)))

/-- The reverse order of opposite native projections also vanishes. -/
theorem nativeSpinorNegative_positive (ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber) :
    s.nativeSpinorNegative (s.nativeSpinorPositive ψ) = 0 := by
  apply ContMDiffSection.ext
  exact fun x => congrArg Subtype.val
    (negativeChiralProjection_positive (positiveChiralProjection (ψ x)))

/-- Actual parallelness splits the FULL connection pairing into its two
original chiral parts; no connection compatibility is supplied as a premise. -/
theorem spinorGradientHermitian_chiralProjections
    (ψ φ : ContMDiffSection I S ∞ s.spinorCore.Fiber) (x : M) :
    s.spinorGradientHermitian ψ φ x =
      s.spinorGradientHermitian (s.nativeSpinorPositive ψ) (s.nativeSpinorPositive φ) x +
      s.spinorGradientHermitian (s.nativeSpinorNegative ψ) (s.nativeSpinorNegative φ) x := by
  rw [s.spinorGradientHermitian_inChart x x (s.smoothFrameLiftCover.mem_cover x),
    s.spinorGradientHermitian_inChart x x (s.smoothFrameLiftCover.mem_cover x),
    s.spinorGradientHermitian_inChart x x (s.smoothFrameLiftCover.mem_cover x),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hp (η : ContMDiffSection I S ∞ s.spinorCore.Fiber) :
      s.spinConnection (s.nativeSpinorPositive η) x
          (s.smoothFrameLiftCover.frameColumn x i x) =
        (positiveChiralProjection
          (s.spinConnection η x (s.smoothFrameLiftCover.frameColumn x i x)) : S) :=
    s.spinConnection_positiveProjection x η ((η.contMDiff x).mdifferentiableAt (by simp)) _
  have hn (η : ContMDiffSection I S ∞ s.spinorCore.Fiber) :
      s.spinConnection (s.nativeSpinorNegative η) x
          (s.smoothFrameLiftCover.frameColumn x i x) =
        (negativeChiralProjection
          (s.spinConnection η x (s.smoothFrameLiftCover.frameColumn x i x)) : S) :=
    s.spinConnection_negativeProjection x η ((η.contMDiff x).mdifferentiableAt (by simp)) _
  rw [hp, hp, hn, hn]
  exact spinorHermitian_chiralProjections _ _

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- The ORIGINAL L2 inner product is the sum of the two actual chiral pairings. -/
theorem spinorL2Inner_chiralProjections (ψ φ : s.SmoothSpinorL2) :
    s.spinorL2Inner ψ φ =
      s.spinorL2Inner (s.nativeSpinorPositive (s.toSpinorSection ψ))
        (s.nativeSpinorPositive (s.toSpinorSection φ)) +
      s.spinorL2Inner (s.nativeSpinorNegative (s.toSpinorSection ψ))
        (s.nativeSpinorNegative (s.toSpinorSection φ)) := by
  change (∫ x, s.spinorHermitianFiber x (s.toSpinorSection ψ x) (s.toSpinorSection φ x)
      ∂s.metricVolume) = _
  have he (x : M) : s.spinorHermitianFiber x (s.toSpinorSection ψ x) (s.toSpinorSection φ x) =
      s.spinorHermitianFiber x (s.nativeSpinorPositive (s.toSpinorSection ψ) x)
        (s.nativeSpinorPositive (s.toSpinorSection φ) x) +
      s.spinorHermitianFiber x (s.nativeSpinorNegative (s.toSpinorSection ψ) x)
        (s.nativeSpinorNegative (s.toSpinorSection φ) x) :=
    spinorHermitian_chiralProjections _ _
  simp_rw [he]
  exact integral_add
    (s.integrable_spinorHermitianFiber _ _
      (s.nativeSpinorPositive _).contMDiff (s.nativeSpinorPositive _).contMDiff)
    (s.integrable_spinorHermitianFiber _ _
      (s.nativeSpinorNegative _).contMDiff (s.nativeSpinorNegative _).contMDiff)

/-- The FULL original H1 inner product splits, including its derivative energy. -/
theorem spinorH1Inner_chiralProjections (ψ φ : s.SmoothSpinorH1) :
    s.spinorH1Inner ψ φ =
      s.spinorH1Inner (s.nativeSpinorPositive (s.toH1SpinorSection ψ))
        (s.nativeSpinorPositive (s.toH1SpinorSection φ)) +
      s.spinorH1Inner (s.nativeSpinorNegative (s.toH1SpinorSection ψ))
        (s.nativeSpinorNegative (s.toH1SpinorSection φ)) := by
  change s.spinorL2Inner (s.smoothSpinorH1ToL2 ψ) (s.smoothSpinorH1ToL2 φ) + _ = _
  rw [s.spinorL2Inner_chiralProjections]
  have hg := fun x => s.spinorGradientHermitian_chiralProjections
    (s.toH1SpinorSection ψ) (s.toH1SpinorSection φ) x
  simp_rw [hg]
  rw [integral_add
    (s.integrable_spinorGradientHermitian _ _
      (s.nativeSpinorPositive _).contMDiff (s.nativeSpinorPositive _).contMDiff)
    (s.integrable_spinorGradientHermitian _ _
      (s.nativeSpinorNegative _).contMDiff (s.nativeSpinorNegative _).contMDiff)]
  let pψ := s.nativeSpinorPositive (s.toH1SpinorSection ψ)
  let pφ := s.nativeSpinorPositive (s.toH1SpinorSection φ)
  let nψ := s.nativeSpinorNegative (s.toH1SpinorSection ψ)
  let nφ := s.nativeSpinorNegative (s.toH1SpinorSection φ)
  let A := s.spinorL2Inner pψ pφ
  let B := s.spinorL2Inner nψ nφ
  let C := ∫ x, s.spinorGradientHermitian pψ pφ x ∂s.metricVolume
  let D := ∫ x, s.spinorGradientHermitian nψ nφ x ∂s.metricVolume
  change (A + B) + (C + D) = (A + C) + (B + D)
  exact add_add_add_comm A B C D

end Smoothability.TangentSpinLift

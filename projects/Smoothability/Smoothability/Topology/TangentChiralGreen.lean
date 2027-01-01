/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorGreen
public import Smoothability.Topology.TangentChiralDirac

/-! # Integrated pairing of the original opposite chiral Dirac operators -/
public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Matrix Topology
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance chiralGreenFull : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance chiralGreenPositive : FiberBundle E(1) (s.chiralSpinorCore 1).Fiber :=
  s.chiralSpinorSmoothAtlas 1
local instance chiralGreenNegative : FiberBundle E(-1) (s.chiralSpinorCore (-1)).Fiber :=
  s.chiralSpinorSmoothAtlas (-1)

/-- The original opposite chiral operators satisfy the integrated pairing through
their actual inclusions into the same original Hermitian spinor bundle. -/
theorem integral_positive_negative_spinorDirac_green
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M]
    (ψ : ∀ y, (s.chiralSpinorCore 1).Fiber y)
    (φ : ∀ y, (s.chiralSpinorCore (-1)).Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, E(1))) ∞
      (fun y => (⟨y, ψ y⟩ : (s.chiralSpinorCore 1).TotalSpace)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E(-1))) ∞
      (fun y => (⟨y, φ y⟩ : (s.chiralSpinorCore (-1)).TotalSpace))) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (∫ x, s.spinorHermitianFiber x
      (s.chiralSpinorInclusion (-1) ⟨x, s.positiveSpinorDirac ψ x⟩).2
      (s.chiralSpinorInclusion (-1) ⟨x, φ x⟩).2 ∂riemannianVolume I M) =
      ∫ x, s.spinorHermitianFiber x (s.chiralSpinorInclusion 1 ⟨x, ψ x⟩).2
        (s.chiralSpinorInclusion 1 ⟨x, s.negativeSpinorDirac φ x⟩).2 ∂riemannianVolume I M := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let P : ∀ y, s.spinorCore.Fiber y := fun y => (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2
  let N : ∀ y, s.spinorCore.Fiber y := fun y => (s.chiralSpinorInclusion (-1) ⟨y, φ y⟩).2
  have hP := s.contMDiff_positiveSpinorInclusion.comp hψ
  have hN := s.contMDiff_negativeSpinorInclusion.comp hφ
  have hp (x) : (s.chiralSpinorInclusion (-1) ⟨x, s.positiveSpinorDirac ψ x⟩).2 =
      s.spinorDirac P x := by
    exact congrArg (fun z : s.spinorCore.TotalSpace => id (α := S) z.2)
      (s.positiveSpinorDirac_inclusion x ψ ((hψ x).mdifferentiableAt (by simp)))
  have hn (x) : (s.chiralSpinorInclusion 1 ⟨x, s.negativeSpinorDirac φ x⟩).2 =
      s.spinorDirac N x := by
    exact congrArg (fun z : s.spinorCore.TotalSpace => id (α := S) z.2)
      (s.negativeSpinorDirac_inclusion x φ ((hφ x).mdifferentiableAt (by simp)))
  simp only [hp, hn]
  exact s.integral_spinorDirac_green P N hP hN

end Smoothability.TangentSpinLift

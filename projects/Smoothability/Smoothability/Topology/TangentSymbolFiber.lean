/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorBundle

/-! # Positive Clifford multiplication on the original tangent spinor fibres

The stored principal point with group coordinate one defines the fibre operator
algebraically. The evaluation law then holds at every actual principal point,
by the original frame action and positive Clifford covariance. No continuity
of the stored identity points or smoothness of the fibre action is asserted.
-/

public section
noncomputable section
open Bundle TauCeti
open scoped Bundle Manifold ContDiff Matrix

namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open PositiveCliffordQuaternionic
local notation "V₄" => Fin 4 → ℝ
local notation "S" => Fin 4 → ℂ
local notation "SpinFour" => spinGroup (realCliffordForm 4 0)

/-- The original positive Clifford action is real-linear in the actual tangent
vector and complex-linear on the original represented spinor fibre. -/
@[expose] def tangentSymbolFiber (s : TangentSpinLift I M) (x : M) :
    TangentSpace I x →ₗ[ℝ]
      (s.spinorCore.Fiber x →ₗ[ℂ] s.spinorCore.Fiber x) := by
  let L : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℝ] (S →ₗ[ℂ] S) :=
    Matrix.toLin'.toLinearMap.restrictScalars ℝ
  let e : V₄ ≃ₗ[ℝ] TangentSpace I x :=
    (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame.toLinearEquiv
  exact L.comp (symbol.comp e.symm.toLinearMap)

/-- The defining coordinates use the actual intrinsic frame of the stored
principal identity point; they make no continuity claim about those points. -/
theorem tangentSymbolFiber_apply (s : TangentSpinLift I M) (x : M)
    (v : TangentSpace I x) (ψ : s.spinorCore.Fiber x) :
    s.tangentSymbolFiber x v ψ =
      symbol ((s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame.symm v) *ᵥ
        (id (α := S) ψ) := rfl

/-- Simultaneous actual frame and spinor evaluation intertwines the global
fibre operator with the original model symbol at every principal point. -/
theorem tangentSymbolFiber_frame_evaluation (s : TangentSpinLift I M)
    (p : s.TotalSpace) (v : V₄) (ψ : S) :
    s.tangentSymbolFiber p.proj ((s.frameProjection p).frame v)
        (s.spinorEvaluation (p, ψ)).2 =
      (s.spinorEvaluation (p, symbol v *ᵥ ψ)).2 := by
  rcases p with ⟨x, a⟩
  let b : SpinFour := a
  have hframe :
      (s.frameProjection (⟨x, a⟩ : s.TotalSpace)).frame v =
        (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame (b • v) := by
    have h := s.frameProjection_rightTranslation
      (⟨x, (1 : SpinFour)⟩ : s.TotalSpace) b v
    change (s.frameProjection (⟨x, (1 : SpinFour) * b⟩ : s.TotalSpace)).frame v = _ at h
    exact (congrArg (fun c : SpinFour =>
      (s.frameProjection (⟨x, c⟩ : s.TotalSpace)).frame v) (one_mul b)).symm.trans h
  have hcoord :
      (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame.symm
          ((s.frameProjection (⟨x, a⟩ : s.TotalSpace)).frame v) = b • v := by
    rw [hframe]
    exact (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame.symm_apply_apply _
  change
    symbol ((s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame.symm
        ((s.frameProjection (⟨x, a⟩ : s.TotalSpace)).frame v)) *ᵥ
      (spinRepresentation b *ᵥ ψ) = spinRepresentation b *ᵥ (symbol v *ᵥ ψ)
  rw [hcoord]
  simpa only [Matrix.mulVec_mulVec] using
    (congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A *ᵥ ψ)
      (spinRepresentation_covariance b v)).symm

/-- At any actual principal point, every original tangent vector acts by its
coordinates in that point's intrinsic frame, on the same original total space. -/
theorem tangentSymbolFiber_evaluation (s : TangentSpinLift I M)
    (p : s.TotalSpace) (v : TangentSpace I p.proj) (ψ : S) :
    (⟨p.proj, s.tangentSymbolFiber p.proj v (s.spinorEvaluation (p, ψ)).2⟩ :
        s.spinorCore.TotalSpace) =
      s.spinorEvaluation (p, symbol ((s.frameProjection p).frame.symm v) *ᵥ ψ) := by
  have h := s.tangentSymbolFiber_frame_evaluation p
    ((s.frameProjection p).frame.symm v) ψ
  rw [(s.frameProjection p).frame.apply_symm_apply v] at h
  exact congrArg (fun φ : s.spinorCore.Fiber p.proj =>
    (⟨p.proj, φ⟩ : s.spinorCore.TotalSpace)) h

end Smoothability.TangentSpinLift

/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSpinHermitian
public import Smoothability.Topology.TangentSymbolAlgebra

/-! # Hermitian pairing on the original represented tangent spinor bundle

The form uses the existing fibre coordinates. Actual Spin preservation proves
that every original principal evaluation and chart yields the same form.
No replacement norm or analytic adjoint is introduced.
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
local notation "S" => Fin 4 → ℂ

/-- The genuine positive Hermitian form on each ORIGINAL complex spinor fibre. -/
@[expose] def spinorHermitianFiber (s : TangentSpinLift I M) (x : M) :
    s.spinorCore.Fiber x →ₛₗ[starRingEnd ℂ] s.spinorCore.Fiber x →ₗ[ℂ] ℂ :=
  spinorHermitian

/-- Conjugate symmetry retains the original fibre and complex action. -/
theorem spinorHermitianFiber_symm (s : TangentSpinLift I M) (x : M)
    (ψ φ : s.spinorCore.Fiber x) :
    s.spinorHermitianFiber x ψ φ = star (s.spinorHermitianFiber x φ ψ) :=
  spinorHermitian_symm ψ φ

/-- Every actual nonzero spinor has strictly positive self-pairing. -/
theorem spinorHermitianFiber_pos (s : TangentSpinLift I M) (x : M)
    (ψ : s.spinorCore.Fiber x) (hψ : ψ ≠ 0) :
    0 < (s.spinorHermitianFiber x ψ ψ).re := spinorHermitian_pos ψ hψ

/-- The form is unchanged in EVERY original core chart, using its actual Spin
transition from the stored fibre chart. No transition preservation is a premise. -/
theorem spinorHermitianFiber_localTriv (s : TangentSpinLift I M) (i : s.Index)
    (x : M) (ψ φ : s.spinorCore.Fiber x) :
    spinorHermitian (s.spinorCore.localTriv i ⟨x, ψ⟩).2
      (s.spinorCore.localTriv i ⟨x, φ⟩).2 = s.spinorHermitianFiber x ψ φ := by
  change spinorHermitian
    (spinLinearRepresentation (cechExtendedTransition s.cover s.spinTransitions
      (cechCoverIndex s.cover s.isCover x) i x) (id (α := S) ψ))
    (spinLinearRepresentation (cechExtendedTransition s.cover s.spinTransitions
      (cechCoverIndex s.cover s.isCover x) i x) (id (α := S) φ)) = _
  exact spinorHermitian_spinLinearRepresentation _ ψ φ

/-- Evaluation at ANY point of the ORIGINAL principal cover is Hermitian.
The stored principal identity points need no continuity or smoothness premise. -/
theorem spinorHermitianFiber_evaluation (s : TangentSpinLift I M)
    (p : s.TotalSpace) (ψ φ : S) :
    s.spinorHermitianFiber p.proj (s.spinorEvaluation (p, ψ)).2
      (s.spinorEvaluation (p, φ)).2 = spinorHermitian ψ φ :=
  spinorHermitian_spinLinearRepresentation p.2 ψ φ

/-- The original tangent positive Clifford action is Hermitian for the actual
bundle form, with its ORIGINAL intrinsic metric frame. -/
theorem spinorHermitianFiber_tangentSymbolFiber (s : TangentSpinLift I M) (x : M)
    (v : TangentSpace I x) (ψ φ : s.spinorCore.Fiber x) :
    s.spinorHermitianFiber x (s.tangentSymbolFiber x v ψ) φ =
      s.spinorHermitianFiber x ψ (s.tangentSymbolFiber x v φ) :=
  spinorHermitian_symbol _ ψ φ

/-- The actual negative Clifford action is skew-Hermitian on the same bundle. -/
theorem spinorHermitianFiber_tangentCliffordFiber (s : TangentSpinLift I M) (x : M)
    (v : TangentSpace I x) (ψ φ : s.spinorCore.Fiber x) :
    s.spinorHermitianFiber x (s.tangentCliffordFiber x v ψ) φ =
      -s.spinorHermitianFiber x ψ (s.tangentCliffordFiber x v φ) :=
  spinorHermitian_negativeSymbol _ ψ φ

end Smoothability.TangentSpinLift

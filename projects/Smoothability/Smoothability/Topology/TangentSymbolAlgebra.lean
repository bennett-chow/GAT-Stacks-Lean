/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSymbolFiber

/-! # Metric and quaternionic identities for the original tangent symbol

All operators act on the original complex spinor fibre. The negative convention
is the scalar multiple `-Complex.I` of the original positive symbol; this changes
the symbol convention, not the Spin representation or the fibre scalar action.
No connection, analytic operator or star compatibility is asserted.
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
local notation "SpinFour" => spinGroup (realCliffordForm 4 0)

/-- The square is the original metric on the actual tangent vector, acting by
the original complex scalar multiplication on its spinor fibre. -/
theorem tangentSymbolFiber_sq (s : TangentSpinLift I M) (x : M)
    (v : TangentSpace I x) (ψ : s.spinorCore.Fiber x) :
    s.tangentSymbolFiber x v (s.tangentSymbolFiber x v ψ) =
      (s.metric.inner x v v : ℂ) • ψ := by
  let e := (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
  have hQ : realCliffordForm 4 0 (e.symm v) = s.metric.inner x v v :=
    e.symm.map_app v
  change symbol (e.symm v) *ᵥ (symbol (e.symm v) *ᵥ (id (α := S) ψ)) =
    (s.metric.inner x v v : ℂ) • (id (α := S) ψ)
  rw [Matrix.mulVec_mulVec, symbol_sq, hQ]
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact algebra_compatible_smul ℂ (s.metric.inner x v v) (id (α := S) ψ)

/-- The actual quaternionic fibre symmetry anticommutes with the positive
symbol on each original tangent vector. -/
theorem spinorQuaternionicFiber_tangentSymbolFiber (s : TangentSpinLift I M) (x : M)
    (v : TangentSpace I x) (ψ : s.spinorCore.Fiber x) :
    s.spinorQuaternionicFiber x (s.tangentSymbolFiber x v ψ) =
      -(s.tangentSymbolFiber x v (s.spinorQuaternionicFiber x ψ)) := by
  let e := (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
  change quaternionic (symbol (e.symm v) *ᵥ (id (α := S) ψ)) =
    -(symbol (e.symm v) *ᵥ quaternionic (id (α := S) ψ))
  exact quaternionic_symbol (e.symm v) (id (α := S) ψ)

/-- The negative metric convention uses the same real tangent fibre and
complex spinor fibre, multiplying only the positive symbol by `-Complex.I`. -/
@[expose] def tangentCliffordFiber (s : TangentSpinLift I M) (x : M) :
    TangentSpace I x →ₗ[ℝ]
      (s.spinorCore.Fiber x →ₗ[ℂ] s.spinorCore.Fiber x) :=
  (-Complex.I) • s.tangentSymbolFiber x

/-- The negative-convention operator retains its literal scalar formula. -/
theorem tangentCliffordFiber_apply (s : TangentSpinLift I M) (x : M)
    (v : TangentSpace I x) (ψ : s.spinorCore.Fiber x) :
    s.tangentCliffordFiber x v ψ = (-Complex.I) • s.tangentSymbolFiber x v ψ := rfl

/-- The negative-convention square is minus the original tangent metric. -/
theorem tangentCliffordFiber_sq (s : TangentSpinLift I M) (x : M)
    (v : TangentSpace I x) (ψ : s.spinorCore.Fiber x) :
    s.tangentCliffordFiber x v (s.tangentCliffordFiber x v ψ) =
      -(s.metric.inner x v v : ℂ) • ψ := by
  change (-Complex.I) • (s.tangentSymbolFiber x v
    ((-Complex.I) • s.tangentSymbolFiber x v ψ)) =
      -(s.metric.inner x v v : ℂ) • ψ
  rw [(s.tangentSymbolFiber x v).map_smul, s.tangentSymbolFiber_sq]
  rw [smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul, neg_smul]

/-- Complex conjugation of `-Complex.I` cancels positive-symbol anticommutation,
so the original quaternionic fibre symmetry commutes with the negative convention. -/
theorem spinorQuaternionicFiber_tangentCliffordFiber (s : TangentSpinLift I M) (x : M)
    (v : TangentSpace I x) (ψ : s.spinorCore.Fiber x) :
    s.spinorQuaternionicFiber x (s.tangentCliffordFiber x v ψ) =
      s.tangentCliffordFiber x v (s.spinorQuaternionicFiber x ψ) := by
  change s.spinorQuaternionicFiber x
    ((-Complex.I) • s.tangentSymbolFiber x v ψ) =
      (-Complex.I) • s.tangentSymbolFiber x v (s.spinorQuaternionicFiber x ψ)
  rw [(s.spinorQuaternionicFiber x).map_smulₛₗ,
    s.spinorQuaternionicFiber_tangentSymbolFiber]
  have hI : (starRingEnd ℂ) (-Complex.I) = Complex.I := Complex.conj_neg_I
  rw [hI, smul_neg, neg_smul]

end Smoothability.TangentSpinLift

/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorHermitian

/-! # Original metric scaling of the spinor Hermitian form under Clifford action

The negative Clifford action is the original fibre operator. Its actual
skew-adjointness and square determine the pairing without any norm replacement.
-/

public section
noncomputable section
open Bundle
open scoped Bundle Manifold ContDiff Matrix

namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Applying the same original Clifford operator in both slots scales the
literal Hermitian pairing by the original squared tangent length. -/
theorem spinorHermitianFiber_tangentClifford_both (s : TangentSpinLift I M) (x : M)
    (v : TangentSpace I x) (ψ φ : s.spinorCore.Fiber x) :
    s.spinorHermitianFiber x (s.tangentCliffordFiber x v ψ)
      (s.tangentCliffordFiber x v φ) =
        (s.metric.inner x v v : ℂ) * s.spinorHermitianFiber x ψ φ := by
  rw [s.spinorHermitianFiber_tangentCliffordFiber, s.tangentCliffordFiber_sq,
    (s.spinorHermitianFiber x ψ).map_smul]
  simp only [smul_eq_mul, neg_mul, neg_neg]

/-- Every column of an actual original quadratic metric frame acts isometrically
for the same spinor Hermitian form. -/
theorem spinorHermitianFiber_tangentClifford_in_frame (s : TangentSpinLift I M) (x : M)
    (e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap))
    (i : Fin 4) (ψ φ : s.spinorCore.Fiber x) :
    s.spinorHermitianFiber x (s.tangentCliffordFiber x (e (Pi.single i 1)) ψ)
      (s.tangentCliffordFiber x (e (Pi.single i 1)) φ) =
        s.spinorHermitianFiber x ψ φ := by
  have hv : s.metric.inner x (e (Pi.single i 1)) (e (Pi.single i 1)) = 1 :=
    (e.map_app (Pi.single i 1)).trans (TauCeti.realCliffordForm_zero_single_one 4 i)
  rw [s.spinorHermitianFiber_tangentClifford_both, hv, Complex.ofReal_one, one_mul]

end Smoothability.TangentSpinLift

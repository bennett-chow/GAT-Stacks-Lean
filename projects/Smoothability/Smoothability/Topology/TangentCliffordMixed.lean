/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSymbolAlgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Polarization of the original negative Clifford square -/

public section
noncomputable section
open Bundle TauCeti
open scoped Bundle Manifold ContDiff

namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Polarizing the negative Clifford square gives the original metric pairing
on two actual tangent vectors, acting on the same complex spinor fibre. -/
theorem tangentCliffordFiber_anticommutator (s : TangentSpinLift I M) (x : M)
    (v w : TangentSpace I x) (ψ : s.spinorCore.Fiber x) :
    s.tangentCliffordFiber x v (s.tangentCliffordFiber x w ψ) +
        s.tangentCliffordFiber x w (s.tangentCliffordFiber x v ψ) =
      -(2 * s.metric.inner x v w : ℂ) • ψ := by
  calc
    _ = s.tangentCliffordFiber x (v + w)
          (s.tangentCliffordFiber x (v + w) ψ) -
        s.tangentCliffordFiber x v (s.tangentCliffordFiber x v ψ) -
        s.tangentCliffordFiber x w (s.tangentCliffordFiber x w ψ) := by
      simp only [map_add, LinearMap.add_apply]
      abel
    _ = (-(s.metric.inner x (v + w) (v + w) : ℂ) +
        (s.metric.inner x v v : ℂ) + (s.metric.inner x w w : ℂ)) • ψ := by
      simp only [s.tangentCliffordFiber_sq, add_smul, neg_smul, sub_neg_eq_add]
    _ = _ := by
      apply congrArg (fun z : ℂ => z • ψ)
      simp only [map_add, add_apply, Complex.ofReal_add]
      rw [s.metric.symm x w v]
      ring

end Smoothability.TangentSpinLift

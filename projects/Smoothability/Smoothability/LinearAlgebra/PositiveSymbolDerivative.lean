/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSymbolSmooth
public import Smoothability.Topology.SpinorOperatorDerivative

/-! # The derivative of the original positive Clifford symbol action -/

public section
noncomputable section
open scoped Matrix Manifold
open TauCeti

namespace Smoothability.PositiveCliffordQuaternionic

local notation "V" => Fin 4 → ℝ
local notation "S" => Fin 4 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The real product rule for the original positive Clifford symbol, retaining
the original manifold tangent vector and both differentiability hypotheses. -/
theorem mvfderiv_symbol_apply {f : M → V} {p : M → S} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x)
    (hp : MDifferentiableAt I 𝓘(ℝ, S) p x) (X : TangentSpace I x) :
    mvfderiv I (fun g => symbol (f g) *ᵥ p g) x X =
      symbol (mvfderiv I f x X) *ᵥ p x + symbol (f x) *ᵥ (mvfderiv I p x X) := by
  have hB : IsBoundedBilinearMap ℝ (fun z : V × S => symbol z.1 *ᵥ z.2) :=
    symbolRealContinuousLinearMap.isBoundedBilinearMap
  have hpair : HasMFDerivAt I 𝓘(ℝ, V × S) (fun g => (f g, p g)) x
      ((mvfderiv I f x).prod (mvfderiv I p x)) :=
    hf.hasMFDerivAt.prodMk hp.hasMFDerivAt
  have happly : HasMFDerivAt I 𝓘(ℝ, S) (fun g => symbol (f g) *ᵥ p g) x
      ((hB.deriv (f x, p x)).comp ((mvfderiv I f x).prod (mvfderiv I p x))) :=
    (hB.hasFDerivAt (f x, p x)).hasMFDerivAt.comp x hpair
  rw [mvfderiv_apply_eq_mfderiv_apply, happly.mfderiv]
  change hB.deriv (f x, p x) (mvfderiv I f x X, mvfderiv I p x X) = _
  exact (hB.deriv_apply (f x, p x) (mvfderiv I f x X, mvfderiv I p x X)).trans
    (add_comm _ _)

end Smoothability.PositiveCliffordQuaternionic

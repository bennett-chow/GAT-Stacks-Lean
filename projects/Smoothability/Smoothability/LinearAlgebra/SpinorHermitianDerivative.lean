/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSpinHermitian
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # The real derivative of the original spinor Hermitian pairing -/

public section
noncomputable section
open scoped Manifold
open TauCeti

namespace Smoothability.PositiveCliffordQuaternionic

local notation "S" => Fin 4 → ℂ

private def spinorHermitianRealBilinear : S →L[ℝ] S →L[ℝ] ℂ :=
  ∑ i : Fin 4, (ContinuousLinearMap.mul ℝ ℂ).bilinearComp
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i : S →L[ℝ] ℂ))
    (ContinuousLinearMap.proj i : S →L[ℝ] ℂ)

private theorem spinorHermitianRealBilinear_apply (ψ φ : S) :
    spinorHermitianRealBilinear ψ φ = spinorHermitian ψ φ := by
  simp [spinorHermitianRealBilinear, spinorHermitian_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The real product rule retains conjugation in the first original spinor argument
and the actual manifold tangent direction. -/
theorem mvfderiv_spinorHermitian {f p : M → S} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, S) f x)
    (hp : MDifferentiableAt I 𝓘(ℝ, S) p x) (X : TangentSpace I x) :
    mvfderiv I (fun g => spinorHermitian (f g) (p g)) x X =
      spinorHermitian (mvfderiv I f x X) (p x) +
        spinorHermitian (f x) (mvfderiv I p x X) := by
  have hB : IsBoundedBilinearMap ℝ (fun z : S × S => spinorHermitian z.1 z.2) := by
    simpa only [spinorHermitianRealBilinear_apply] using
      spinorHermitianRealBilinear.isBoundedBilinearMap
  have hpair : HasMFDerivAt I 𝓘(ℝ, S × S) (fun g => (f g, p g)) x
      ((mvfderiv I f x).prod (mvfderiv I p x)) :=
    hf.hasMFDerivAt.prodMk hp.hasMFDerivAt
  have happly : HasMFDerivAt I 𝓘(ℝ, ℂ) (fun g => spinorHermitian (f g) (p g)) x
      ((hB.deriv (f x, p x)).comp ((mvfderiv I f x).prod (mvfderiv I p x))) :=
    (hB.hasFDerivAt (f x, p x)).hasMFDerivAt.comp x hpair
  rw [mvfderiv_apply_eq_mfderiv_apply, happly.mfderiv]
  change hB.deriv (f x, p x) (mvfderiv I f x X, mvfderiv I p x X) = _
  exact (hB.deriv_apply (f x, p x) (mvfderiv I f x X, mvfderiv I p x X)).trans
    (add_comm _ _)

end Smoothability.PositiveCliffordQuaternionic

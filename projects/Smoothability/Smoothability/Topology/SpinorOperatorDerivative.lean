/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Complex.Basic

/-! # The real derivative of the original complex spinor evaluation

Real bilinear evaluation preserves the original complex-linear operator
values and the original manifold tangent vector.
-/

public section
noncomputable section

open scoped Manifold

namespace Smoothability

local notation "S" => Fin 4 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The product rule on the original real manifold for a differentiable family
of complex-linear spinor operators applied to a differentiable spinor function. -/
theorem mvfderiv_spinor_operator_apply
    {T : M → (S →L[ℂ] S)} {f : M → S} {x : M}
    (hT : MDifferentiableAt I 𝓘(ℝ, S →L[ℂ] S) T x)
    (hf : MDifferentiableAt I 𝓘(ℝ, S) f x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y => T y (f y)) x v =
      (mvfderiv I T x v) (f x) + T x (mvfderiv I f x v) := by
  let B : (S →L[ℂ] S) →L[ℝ] S →L[ℝ] S :=
    ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ
  have hB : IsBoundedBilinearMap ℝ
      (fun p : (S →L[ℂ] S) × S => p.1 p.2) :=
    B.isBoundedBilinearMap
  have hpair : HasMFDerivAt I 𝓘(ℝ, (S →L[ℂ] S) × S)
      (fun y => (T y, f y)) x
      ((mvfderiv I T x).prod (mvfderiv I f x)) :=
    hT.hasMFDerivAt.prodMk hf.hasMFDerivAt
  have happly : HasMFDerivAt I 𝓘(ℝ, S) (fun y => T y (f y)) x
      ((hB.deriv (T x, f x)).comp
        ((mvfderiv I T x).prod (mvfderiv I f x))) :=
    (hB.hasFDerivAt (T x, f x)).hasMFDerivAt.comp x hpair
  rw [mvfderiv_apply_eq_mfderiv_apply, happly.mfderiv]
  change hB.deriv (T x, f x) (mvfderiv I T x v, mvfderiv I f x v) =
    (mvfderiv I T x v) (f x) + T x (mvfderiv I f x v)
  exact (hB.deriv_apply (T x, f x)
    (mvfderiv I T x v, mvfderiv I f x v)).trans (add_comm _ _)

end Smoothability

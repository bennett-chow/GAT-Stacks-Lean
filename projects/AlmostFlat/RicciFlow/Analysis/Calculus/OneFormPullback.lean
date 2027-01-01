/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! # Actual coordinate derivatives of vector-valued one-form pullbacks

This is the one-form specialization of Mathlib's exterior derivative pullback
theorem, expressed in continuous-linear-map coordinates. In particular the
second derivatives of the actual map cancel, rather than being supplied as
separate compatible data.
-/

noncomputable section
open ContinuousAlternatingMap
open scoped ContDiff
variable {P Q V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem exterior_one {omega : P → P →L[ℝ] V} {x : P}
    (homega : DifferentiableAt ℝ omega x) (u v : P) :
    extDeriv (fun y => ofSubsingleton ℝ P V (0 : Fin 1) (omega y)) x ![u, v] =
      fderiv ℝ (fun y => omega y v) x u - fderiv ℝ (fun y => omega y u) x v := by
  have hd : DifferentiableAt ℝ
      (fun y => ofSubsingleton ℝ P V (0 : Fin 1) (omega y)) x :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := P) (F := V) (0 : Fin 1)).toContinuousLinearEquiv
      |>.differentiableAt.comp x homega
  rw [extDeriv_apply hd]
  simp [Fin.sum_univ_two, ofSubsingleton_apply_apply, Fin.removeNth_apply, sub_eq_add_neg]

/-- Antisymmetrizing the actual derivative of a pullback one-form gives the
pullback of the actual antisymmetric derivative. Only C2 regularity of the map
and differentiability of the form at its image are required. -/
theorem DifferentiableAt.fderiv_oneForm_pullback_sub
    {omega : Q → Q →L[ℝ] V} {f : P → Q} {x : P}
    (homega : DifferentiableAt ℝ omega (f x)) (hf : ContDiffAt ℝ 2 f x) (u v : P) :
    fderiv ℝ (fun y => omega (f y) (fderiv ℝ f y v)) x u -
      fderiv ℝ (fun y => omega (f y) (fderiv ℝ f y u)) x v =
      fderiv ℝ (fun z => omega z (fderiv ℝ f x v)) (f x) (fderiv ℝ f x u) -
        fderiv ℝ (fun z => omega z (fderiv ℝ f x u)) (f x) (fderiv ℝ f x v) := by
  let η := fun z => ofSubsingleton ℝ Q V (0 : Fin 1) (omega z)
  have hη : DifferentiableAt ℝ η (f x) :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := Q) (F := V) (0 : Fin 1)).toContinuousLinearEquiv
      |>.differentiableAt.comp (f x) homega
  have he := congrArg (fun a : P [⋀^Fin 2]→L[ℝ] V => a ![u, v])
    (extDeriv_pullback hη hf (by norm_num))
  have hfun : (fun y => (η (f y)).compContinuousLinearMap (fderiv ℝ f y)) =
      fun y => ofSubsingleton ℝ P V (0 : Fin 1) ((omega (f y)).comp (fderiv ℝ f y)) := by
    funext y
    ext w
    rfl
  rw [hfun] at he
  have hdf := (hf.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt_one
  have hp : DifferentiableAt ℝ (fun y => (omega (f y)).comp (fderiv ℝ f y)) x :=
    (homega.comp x (hf.differentiableAt (by norm_num))).clm_comp hdf
  rw [exterior_one hp] at he
  rw [compContinuousLinearMap_apply] at he
  have hv : (fderiv ℝ f x) ∘ ![u, v] = ![fderiv ℝ f x u, fderiv ℝ f x v] := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at he
  exact he.trans (exterior_one homega _ _)

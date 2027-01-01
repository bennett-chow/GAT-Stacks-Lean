/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! # The canonical vector-field bracket of an inverse Maurer--Cartan coframe -/

noncomputable section
open Set Filter
open scoped Topology
namespace LocalCoframe
variable {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual inverse fields of a differentiable Maurer--Cartan coframe
realize its bilinear bracket with Mathlib's convention `DW(V) - DV(W)`.
No bracket identity for the vector fields is supplied as an assumption. -/
theorem lieBracket_inverse_coframe
    (theta : Q → Q →L[ℝ] E) (A : Q → E →L[ℝ] Q)
    (B : E →L[ℝ] E →L[ℝ] E) {U : Set Q} (hU : IsOpen U)
    (htheta : DifferentiableOn ℝ theta U) (hA : DifferentiableOn ℝ A U)
    (hinverse : ∀ x ∈ U, (theta x).comp (A x) = ContinuousLinearMap.id ℝ E ∧
      (A x).comp (theta x) = ContinuousLinearMap.id ℝ Q)
    (hMC : ∀ x ∈ U, ∀ u v : Q,
      fderiv ℝ theta x u v - fderiv ℝ theta x v u + B (theta x u) (theta x v) = 0)
    (u v : E) {x : Q} (hx : x ∈ U) :
    VectorField.lieBracket ℝ (fun y => A y u) (fun y => A y v) x = A x (B u v) := by
  have ht := (htheta x hx).differentiableAt (hU.mem_nhds hx)
  have ha := (hA x hx).differentiableAt (hU.mem_nhds hx)
  have hright (w : E) : theta x (A x w) = w :=
    congrArg (fun T : E →L[ℝ] E => T w) (hinverse x hx).1
  have hder (w : E) (z : Q) :
      theta x (fderiv ℝ (fun y => A y w) x z) = -fderiv ℝ theta x z (A x w) := by
    have he : (fun y => theta y (A y w)) =ᶠ[𝓝 x] (fun _ => w) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact congrArg (fun T : E →L[ℝ] E => T w) (hinverse y hy).1
    have hd := congrArg (fun T : Q →L[ℝ] E => T z) he.fderiv_eq
    rw [fderiv_clm_apply ht (ha.clm_apply (differentiableAt_const w))] at hd
    simp only [fderiv_fun_const, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] at hd
    exact eq_neg_iff_add_eq_zero.mpr hd
  apply (ContinuousLinearMap.leftInverse_of_comp (hinverse x hx).2).injective
  rw [VectorField.lieBracket, map_sub, hder, hder, hright]
  have hm := hMC x hx (A x u) (A x v)
  rw [hright, hright] at hm
  apply sub_eq_zero.mp
  calc
    _ = -(fderiv ℝ theta x (A x u) (A x v) -
        fderiv ℝ theta x (A x v) (A x u) + B u v) := by abel
    _ = 0 := by rw [hm, neg_zero]

end LocalCoframe

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! # Differential identities before a structure tensor is a Lie bracket

These are identities of actual ordinary derivatives. The bilinear tensor is
only skew-symmetric; Jacobi is not assumed. They provide the cancellation
needed to prove Jacobi from limiting structure equations.
-/

noncomputable section
open scoped ContDiff
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual antisymmetric derivative of a C2 one-form is closed, written
in three constant coordinate directions. -/
theorem ContDiffAt.fderiv_alternating_cyclic
    {omega : P → P →L[ℝ] E} {x : P} (homega : ContDiffAt ℝ 2 omega x) (u v w : P) :
    fderiv ℝ (fun y => fderiv ℝ omega y v w - fderiv ℝ omega y w v) x u +
      fderiv ℝ (fun y => fderiv ℝ omega y w u - fderiv ℝ omega y u w) x v +
      fderiv ℝ (fun y => fderiv ℝ omega y u v - fderiv ℝ omega y v u) x w = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ omega) x :=
    (homega.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt_one
  have heval (a b : P) : DifferentiableAt ℝ (fun y => fderiv ℝ omega y a b) x :=
    (hd.clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const b)
  have hder (a b c : P) : fderiv ℝ (fun y => fderiv ℝ omega y a b) x c =
      fderiv ℝ (fderiv ℝ omega) x c a b := by
    rw [fderiv_clm_apply (hd.clm_apply (differentiableAt_const a)) (differentiableAt_const b),
      fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  rw [fderiv_fun_sub (heval v w) (heval w v), fderiv_fun_sub (heval w u) (heval u w),
    fderiv_fun_sub (heval u v) (heval v u)]
  simp only [sub_apply, hder]
  have hs := homega.isSymmSndFDerivAt (by norm_num)
  rw [hs u v, hs w u, hs v w]
  abel

/-- The cyclic derivative of a skew bilinear expression depends only on the
antisymmetric derivative of the one-form, with no Jacobi hypothesis. -/
theorem DifferentiableAt.fderiv_bilinear_cyclic
    (B : E →L[ℝ] E →L[ℝ] F) (hskew : ∀ a b, B a b = -B b a)
    {omega : P → P →L[ℝ] E} {x : P} (homega : DifferentiableAt ℝ omega x) (u v w : P) :
    fderiv ℝ (fun y => B (omega y v) (omega y w)) x u +
      fderiv ℝ (fun y => B (omega y w) (omega y u)) x v +
      fderiv ℝ (fun y => B (omega y u) (omega y v)) x w =
    B (fderiv ℝ omega x u v - fderiv ℝ omega x v u) (omega x w) +
      B (fderiv ℝ omega x v w - fderiv ℝ omega x w v) (omega x u) +
      B (fderiv ℝ omega x w u - fderiv ℝ omega x u w) (omega x v) := by
  have heval (a : P) := homega.clm_apply (differentiableAt_const a)
  have hder (a b : P) : fderiv ℝ (fun y => omega y a) x b = fderiv ℝ omega x b a := by
    rw [fderiv_clm_apply homega (differentiableAt_const a)]
    simp
  rw [B.fderiv_of_bilinear (heval v) (heval w),
    B.fderiv_of_bilinear (heval w) (heval u),
    B.fderiv_of_bilinear (heval u) (heval v)]
  simp only [add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, hder, map_sub, sub_apply]
  rw [hskew (omega x v) (fderiv ℝ omega x u w),
    hskew (omega x w) (fderiv ℝ omega x v u),
    hskew (omega x u) (fderiv ℝ omega x w v)]
  abel

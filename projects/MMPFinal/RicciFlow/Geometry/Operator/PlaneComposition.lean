/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!
# Actual manifold derivatives of two-coordinate compositions

The Frechet derivative is decomposed into its two coordinate directions.
The manifold chain rule then identifies the actual directional derivative,
keeping tangent-space identifications explicit.
-/

noncomputable section
namespace PlaneCalculus
/-- Decompose a genuine plane derivative into its coordinate derivatives. -/
theorem fderiv_plane_apply
    {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hF : DifferentiableAt ℝ F z)
    (u : ℝ × ℝ) :
    fderiv ℝ F z u =
      deriv (fun x => F (x,z.2)) z.1 * u.1 +
        deriv (fun y => F (z.1,y)) z.2 * u.2 := by
  have hx := (hF.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
  have hy := (hF.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
  change deriv (fun x => F (x,z.2)) z.1 = fderiv ℝ F z (1,0) at hx
  change deriv (fun y => F (z.1,y)) z.2 = fderiv ℝ F z (0,1) at hy
  rw [hx,hy]
  have hu : u = u.1 • ((1,0) : ℝ × ℝ) + u.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [hu, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring
end PlaneCalculus
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Apply the actual manifold chain rule to two scalar coordinates. -/
theorem mvfderiv_plane_comp_apply
    {F : ℝ × ℝ → ℝ} {X Y : M → ℝ} {x : M}
    (hX : MDifferentiableAt I 𝓘(ℝ, ℝ) X x)
    (hY : MDifferentiableAt I 𝓘(ℝ, ℝ) Y x)
    (hF : DifferentiableAt ℝ F (X x, Y x)) (v : TangentSpace I x) :
    mvfderiv I (fun y => F (X y, Y y)) x v =
      deriv (fun u => F (u, Y x)) (X x) * mvfderiv I X x v +
        deriv (fun u => F (X x, u)) (Y x) * mvfderiv I Y x v := by
  have hc := mvfderiv_comp_apply (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)
    (f := fun y => (X y, Y y)) (g := F) x hF.mdifferentiableAt
      (hX.prodMk_space hY) v
  let u : ℝ × ℝ := NormedSpace.fromTangentSpace (X x, Y x)
    (mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun y => (X y, Y y)) x v)
  rw [mvfderiv_eq_fderiv] at hc
  change mvfderiv I (fun y => F (X y, Y y)) x v =
    fderiv ℝ F (X x, Y x) u at hc
  have hx := mvfderiv_comp_apply (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)
    (f := fun y => (X y, Y y)) (g := Prod.fst) x
    differentiable_fst.differentiableAt.mdifferentiableAt (hX.prodMk_space hY) v
  rw [mvfderiv_eq_fderiv, fderiv_fst] at hx
  change mvfderiv I X x v = u.1 at hx
  have hy := mvfderiv_comp_apply (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)
    (f := fun y => (X y, Y y)) (g := Prod.snd) x
    differentiable_snd.differentiableAt.mdifferentiableAt (hX.prodMk_space hY) v
  rw [mvfderiv_eq_fderiv, fderiv_snd] at hy
  change mvfderiv I Y x v = u.2 at hy
  rw [hc, PlaneCalculus.fderiv_plane_apply hF, hx, hy]
end DifferentialGeometry.Geometry.Operator


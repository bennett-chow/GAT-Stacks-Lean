/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.PolarOperators

/-! # Directional scalar differentiation in the ambient Schwarzschild parameters -/

noncomputable section

open Manifold DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.Schwarzschild.Polar

/-- Ordinary differentiability together with its evaluation in one specified direction. -/
structure HasDirectionalDerivative (f : Coordinates → ℝ) (w v : Coordinates) (d : ℝ) : Prop where
  differentiableAt : DifferentiableAt ℝ f w
  along : HasLineDerivAt ℝ f d w v

namespace HasDirectionalDerivative

variable {w v : Coordinates} {f g : Coordinates → ℝ} {a b : ℝ}

theorem const (c : ℝ) : HasDirectionalDerivative (fun _ => c) w v 0 :=
  ⟨differentiableAt_const _,hasDerivAt_const 0 c⟩

theorem coordinate_eval (k : Fin 5) : HasDirectionalDerivative (coordinate k) w v (v k) :=
  ⟨(coordinate k).differentiableAt,(coordinate k).hasFDerivAt.hasLineDerivAt _⟩

theorem comp {h : ℝ → ℝ} {e : ℝ} (hh : HasDerivAt h e (f w))
    (hf : HasDirectionalDerivative f w v a) :
    HasDirectionalDerivative (fun t => h (f t)) w v (e*a) := by
  refine ⟨hh.differentiableAt.comp w hf.differentiableAt,?_⟩
  unfold HasLineDerivAt
  exact (show HasDerivAt h e (f (w+(0:ℝ)•v)) by simpa using hh).comp 0 hf.along

theorem add (hf : HasDirectionalDerivative f w v a) (hg : HasDirectionalDerivative g w v b) :
    HasDirectionalDerivative (fun z => f z + g z) w v (a+b) :=
  ⟨hf.differentiableAt.add hg.differentiableAt,hf.along.add hg.along⟩

theorem sub (hf : HasDirectionalDerivative f w v a) (hg : HasDirectionalDerivative g w v b) :
    HasDirectionalDerivative (fun z => f z - g z) w v (a-b) :=
  ⟨hf.differentiableAt.sub hg.differentiableAt,hf.along.sub hg.along⟩

theorem mul (hf : HasDirectionalDerivative f w v a) (hg : HasDirectionalDerivative g w v b) :
    HasDirectionalDerivative (fun z => f z * g z) w v (a*g w+f w*b) := by
  refine ⟨hf.differentiableAt.mul hg.differentiableAt,?_⟩
  unfold HasLineDerivAt
  simpa only [zero_smul,add_zero,Pi.mul_def] using hf.along.mul hg.along

theorem div (hf : HasDirectionalDerivative f w v a) (hg : HasDirectionalDerivative g w v b)
    (h : g w ≠ 0) :
    HasDirectionalDerivative (fun z => f z / g z) w v ((a*g w-f w*b)/g w^2) := by
  refine ⟨?_,?_⟩
  · simpa only [div_eq_mul_inv,Pi.mul_def,Pi.inv_def] using
      hf.differentiableAt.mul (hg.differentiableAt.inv h)
  · unfold HasLineDerivAt
    simpa only [zero_smul,add_zero,Pi.div_def] using hf.along.div hg.along (by simpa using h)

theorem congr (hf : HasDirectionalDerivative f w v a) (h : a = b) :
    HasDirectionalDerivative f w v b := h ▸ hf

theorem partialField_eq {m : ℝ} {p : regular m} {i : Fin 5}
    (hf : HasDirectionalDerivative f p.val (axis i) a) :
    partialField (fun w : regular m => f w.val) i p = a := by
  rw [partialField,field_apply]
  erw [mvfderiv_restrictOpen (I := 𝓘(ℝ,Coordinates)) (regular m) f p (axis i)
    hf.differentiableAt.mdifferentiableAt,mvfderiv_model_apply_eq_fderiv,
    ← hf.differentiableAt.lineDeriv_eq_fderiv,hf.along.lineDeriv]

end HasDirectionalDerivative

end DifferentialGeometry.Schwarzschild.Polar

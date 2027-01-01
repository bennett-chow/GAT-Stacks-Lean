/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.MaximumPrinciple
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Passing the actual coordinate parabolic equation to a derivative limit -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Pointwise convergence of the actual time, gradient and Hessian derivatives
and coefficients passes the coordinate parabolic operator to the limit. -/
theorem cylinderOperator_tendsto
    (a b : ℝ) (e : ι → E) (t : ℝ) (x : E)
    (A : ℕ → ℝ → E → Matrix ι ι ℝ) (Alim : ℝ → E → Matrix ι ι ℝ)
    (drift : ℕ → ℝ → E → E) (driftlim : ℝ → E → E)
    (f : ℕ → ℝ → E → ℝ) (u : ℝ → E → ℝ)
    (hA : ∀ i j, Tendsto (fun n => A n t x i j) atTop (𝓝 (Alim t x i j)))
    (hB : Tendsto (fun n => drift n t x) atTop (𝓝 (driftlim t x)))
    (htime : Tendsto (fun n => derivWithin (fun s => f n s x) (Icc a b) t)
      atTop (𝓝 (derivWithin (fun s => u s x) (Icc a b) t)))
    (hgrad : Tendsto (fun n => iteratedFDeriv ℝ 1 (f n t) x)
      atTop (𝓝 (iteratedFDeriv ℝ 1 (u t) x)))
    (hhess : Tendsto (fun n => iteratedFDeriv ℝ 2 (f n t) x)
      atTop (𝓝 (iteratedFDeriv ℝ 2 (u t) x))) :
    Tendsto (fun n => cylinderOperator a b e (A n) (drift n) (f n) t x)
      atTop (𝓝 (cylinderOperator a b e Alim driftlim u t x)) := by
  have hsecond (i j : ι) : Tendsto
      (fun n => fderiv ℝ (fderiv ℝ (f n t)) x (e i) (e j)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (u t)) x (e i) (e j))) := by
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
      hhess.eval (tendsto_const_nhds (x := ![e i, e j]))
  have hfirst : Tendsto (fun n => fderiv ℝ (f n t) x (drift n t x)) atTop
      (𝓝 (fderiv ℝ (u t) x (driftlim t x))) := by
    simpa only [iteratedFDeriv_one_apply] using
      hgrad.eval (tendsto_pi_nhds.mpr (fun _ : Fin 1 => hB))
  exact (htime.sub (tendsto_finsetSum _ (fun i _ =>
    tendsto_finsetSum _ (fun j _ => (hA i j).mul (hsecond i j))))).sub hfirst

/-- An eventual equation for the original solutions passes to the same actual
limit equation, including a time endpoint when the within-derivatives converge. -/
theorem cylinder_equation_of_tendsto
    (a b : ℝ) (e : ι → E) (t : ℝ) (x : E)
    (A : ℕ → ℝ → E → Matrix ι ι ℝ) (Alim : ℝ → E → Matrix ι ι ℝ)
    (drift : ℕ → ℝ → E → E) (driftlim : ℝ → E → E)
    (c : ℕ → ℝ → E → ℝ) (clim : ℝ → E → ℝ)
    (f : ℕ → ℝ → E → ℝ) (u : ℝ → E → ℝ)
    (hA : ∀ i j, Tendsto (fun n => A n t x i j) atTop (𝓝 (Alim t x i j)))
    (hB : Tendsto (fun n => drift n t x) atTop (𝓝 (driftlim t x)))
    (hc : Tendsto (fun n => c n t x) atTop (𝓝 (clim t x)))
    (hf : Tendsto (fun n => f n t x) atTop (𝓝 (u t x)))
    (htime : Tendsto (fun n => derivWithin (fun s => f n s x) (Icc a b) t)
      atTop (𝓝 (derivWithin (fun s => u s x) (Icc a b) t)))
    (hgrad : Tendsto (fun n => iteratedFDeriv ℝ 1 (f n t) x)
      atTop (𝓝 (iteratedFDeriv ℝ 1 (u t) x)))
    (hhess : Tendsto (fun n => iteratedFDeriv ℝ 2 (f n t) x)
      atTop (𝓝 (iteratedFDeriv ℝ 2 (u t) x)))
    (hPDE : ∀ᶠ n in atTop,
      cylinderOperator a b e (A n) (drift n) (f n) t x = c n t x * f n t x) :
    cylinderOperator a b e Alim driftlim u t x = clim t x * u t x := by
  have hL := cylinderOperator_tendsto a b e t x A Alim drift driftlim f u hA hB htime hgrad hhess
  exact tendsto_nhds_unique (hL.congr' hPDE) (hc.mul hf)

end RicciFlow.Analysis.Parabolic.LocalCylinder

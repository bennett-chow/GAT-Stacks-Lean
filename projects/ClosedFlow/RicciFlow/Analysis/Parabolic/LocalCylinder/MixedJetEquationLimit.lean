/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.OperatorLimit

/-! # The original coordinate equation survives actual mixed-jet convergence -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Actual mixed-jet convergence and coefficient convergence pass an eventual
coordinate equation to the same scalar limit, with the original within-time
derivatives retained. No new jet or PDE witness is introduced. -/
theorem cylinder_equation_of_mixed_jet_limits
    (a b : ℝ) (e : ι → E) (t : ℝ) (x : E)
    (A : ℕ → ℝ → E → Matrix ι ι ℝ) (Alim : ℝ → E → Matrix ι ι ℝ)
    (drift : ℕ → ℝ → E → E) (driftlim : ℝ → E → E)
    (c : ℕ → ℝ → E → ℝ) (clim : ℝ → E → ℝ)
    (f : ℕ → ℝ → E → ℝ) (u : ℝ → E → ℝ)
    (hA : ∀ i j, Tendsto (fun n => A n t x i j) atTop (𝓝 (Alim t x i j)))
    (hB : Tendsto (fun n => drift n t x) atTop (𝓝 (driftlim t x)))
    (hc : Tendsto (fun n => c n t x) atTop (𝓝 (clim t x)))
    (hjet : ∀ k m, Tendsto
      (fun n => iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin k (fun s => f n s y) (Icc a b) t) x)
      atTop (𝓝 (iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin k (fun s => u s y) (Icc a b) t) x)))
    (hPDE : ∀ᶠ n in atTop,
      cylinderOperator a b e (A n) (drift n) (f n) t x = c n t x * f n t x) :
    cylinderOperator a b e Alim driftlim u t x = clim t x * u t x := by
  have hzero : Tendsto (fun n => f n t x) atTop (𝓝 (u t x)) := by
    simpa only [iteratedFDeriv_zero_apply, iteratedDerivWithin_zero] using
      (hjet 0 0).eval (tendsto_const_nhds (x := fun _ : Fin 0 => (0 : E)))
  have htime : Tendsto (fun n => derivWithin (fun s => f n s x) (Icc a b) t)
      atTop (𝓝 (derivWithin (fun s => u s x) (Icc a b) t)) := by
    simpa only [iteratedFDeriv_zero_apply, iteratedDerivWithin_one] using
      (hjet 1 0).eval (tendsto_const_nhds (x := fun _ : Fin 0 => (0 : E)))
  apply cylinder_equation_of_tendsto a b e t x A Alim drift driftlim c clim f u
    hA hB hc hzero htime
  · simpa only [iteratedDerivWithin_zero] using hjet 0 1
  · simpa only [iteratedDerivWithin_zero] using hjet 0 2
  · exact hPDE

end RicciFlow.Analysis.Parabolic.LocalCylinder

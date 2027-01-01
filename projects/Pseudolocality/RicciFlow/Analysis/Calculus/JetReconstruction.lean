/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Actual iterated derivatives reconstructed from successor identities -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A family satisfying actual within-derivative successor identities is the
iterated within-derivative family of its zeroth member. -/
theorem iteratedDerivWithin_eq_of_successor_derivatives
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (g : ℕ → ℝ → F)
    (hg : ∀ k, ∀ t ∈ J, HasDerivWithinAt (g k) (g (k + 1) t) J t)
    (k : ℕ) {t : ℝ} (ht : t ∈ J) : iteratedDerivWithin k (g 0) J t = g k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    rw [derivWithin_congr (fun s hs => ih hs) (ih ht)]
    exact (hg k t ht).derivWithin (hJ t ht)

/-- A compatible multilinear successor family is precisely the actual spatial
jet family of the scalar or vector-valued zeroth member. -/
theorem iteratedFDeriv_eq_of_successor_derivatives
    {U : Set E} (hU : IsOpen U)
    (g : ∀ m : ℕ, E → E [×m]→L[ℝ] F)
    (hg : ∀ m, ∀ x ∈ U, HasFDerivAt (g m)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
        (g (m + 1) x)) x)
    (m : ℕ) {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ m (fun y => continuousMultilinearCurryFin0 ℝ E F (g 0 y)) x = g m x := by
  induction m generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      LinearIsometryEquiv.symm_apply_apply]
  | succ m ih =>
    have heq : iteratedFDeriv ℝ m
        (fun y => continuousMultilinearCurryFin0 ℝ E F (g 0 y)) =ᶠ[𝓝 x] g m := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, heq.fderiv_eq, (hg m x hx).fderiv]
    exact LinearIsometryEquiv.symm_apply_apply _ _

end RicciFlow.Analysis.Calculus

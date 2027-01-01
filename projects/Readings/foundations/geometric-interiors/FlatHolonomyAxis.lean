/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Parallel circle fibers on a closed oriented flat three-manifold

A third-turn cycling the three perpendicular half-turn axes forces a fixed
point in the actual group of affine transformations. This proof uses no
assumption on the basis of the translation lattice. We also recover a
primitive integral direction and test a concrete flat torus quotient.
-/

set_option autoImplicit false
noncomputable section

open Function Matrix Metric
namespace RicciFlow.Geometrization.FlatHolonomyAxis

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Torus := Fin 3 → AddCircle (1 : ℝ)

/-- A cyclic third-turn in a frame formed by three perpendicular axes. -/
def turn (p : Space) : Space := !₂[p 2, p 0, p 1]

/-- The half-turn about the first of those axes. -/
def half (p : Space) : Space := !₂[p 0, -p 1, -p 2]

private def cubeVector (d : Space) : Space := !₂[d 0+d 1+d 2,d 0+d 1+d 2,d 0+d 1+d 2]

/-- A group acting freely on Euclidean three-space cannot contain affine
lifts of the cyclic third-turn and one of its perpendicular coordinate
half-turns. The choices of translation parts are unrestricted. -/
-- BEGIN READER free_group_excludes_tetrahedral
theorem free_group_excludes_tetrahedral (Γ : Subgroup (Equiv.Perm Space))
    (free : ∀ g ∈ Γ, ∀ p, g p = p → g = 1)
    (f h : Equiv.Perm Space) (hf : f ∈ Γ) (hh : h ∈ Γ) (d e : Space)
    (cycleLift : ∀ p, f p = turn p + d) (halfLift : ∀ p, h p = half p + e) : False := by
  let y := cubeVector d
  have cube (p : Space) : (f ^ 3) p = p + y := by
    rw [pow_succ, pow_succ, pow_one]
    simp only [Equiv.Perm.mul_apply, cycleLift]
    ext i
    fin_cases i <;> simp [y, cubeVector, turn] <;> ring
  have inverse (p : Space) : h⁻¹ p = half (p - e) := by
    apply h.injective
    change h (h.symm p) = h (half (p - e))
    rw [h.apply_symm_apply, halfLift]
    ext i
    fin_cases i <;> simp [half]
  let k := h * f ^ 3 * h⁻¹ * f
  have hk : k ∈ Γ := Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hh (Γ.pow_mem hf 3)) (Γ.inv_mem hh)) hf
  have action (p : Space) : k p = half y + (turn p + d) := by
    simp only [k, Equiv.Perm.mul_apply, cube, inverse, cycleLift, halfLift]
    ext i
    fin_cases i <;> simp [half, turn] <;> ring
  let center : Space := (1/3 : ℝ) • (k 0 + k (k 0))
  have fixed : k center = center := by
    rw [action]
    ext i
    fin_cases i <;> simp [center, action, y, cubeVector, half, turn] <;> ring
  have ident := free k hk center fixed
  let unit : Space := !₂[1,0,0]
  have atZero := action 0
  have atUnit := action unit
  rw [ident] at atZero atUnit
  have z := congrArg (fun p : Space => p 0) atZero
  have u := congrArg (fun p : Space => p 0) atUnit
  simp [unit, half, turn] at z u
  linarith
-- END READER free_group_excludes_tetrahedral

/-- A genuinely integral fixed axis. The determinant is computed in any
basis of the translation lattice. A nonzero kernel vector can be divided
by the gcd of all its coordinates, keeping the exact eigenvalue one. -/
-- BEGIN READER primitive_integral_fixed_axis
theorem primitive_integral_fixed_axis (A : Matrix (Fin 3) (Fin 3) ℤ) (singular : (A - 1).det = 0) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ Finset.univ.gcd v = 1 ∧ A *ᵥ v = v := by
  obtain ⟨w, hw, ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  obtain ⟨v, factor, primitive⟩ := Finset.univ.extract_gcd w Finset.univ_nonempty
  let n := Finset.univ.gcd w
  have hn : n ≠ 0 := by
    intro zero
    apply hw
    ext i
    exact (Finset.gcd_eq_zero_iff.mp zero) i (Finset.mem_univ _)
  have scale : w = n • v := funext (fun i => factor i (Finset.mem_univ _))
  have nonzero : v ≠ 0 := by
    intro zero
    simp [scale, zero] at hw
  rw [scale, Matrix.mulVec_smul] at ker
  have vanish := (smul_eq_zero.mp ker).resolve_left hn
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at vanish
  exact ⟨v, nonzero, primitive, vanish⟩
-- END READER primitive_integral_fixed_axis

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Half a period on the unit-period circle. -/
def step : AddCircle (1 : ℝ) := ((1/2 : ℝ) : AddCircle (1 : ℝ))

private theorem step_twice : step + step = 0 := by
  rw [step, ← AddCircle.coe_add]
  norm_num

private theorem step_ne : step ≠ 0 := by
  apply mt (AddCircle.coe_eq_zero_iff_of_mem_Ico
    (show (1/2 : ℝ) ∈ Set.Ico 0 1 by constructor <;> norm_num)).mp
  norm_num

/-- The first explicit affine map of the three-torus. -/
def alpha (p : Torus) : Torus := ![p 0 + step, -(p 1), -(p 2)]

/-- The second explicit affine map of the three-torus. -/
def beta (p : Torus) : Torus := ![-(p 0), p 1 + step, -(p 2) + step]

private theorem neg_step : -step = step := neg_eq_iff_add_eq_zero.mpr step_twice

/-- On the actual three-torus the two generators are commuting involutions.
Neither generator nor their product fixes a point, even though each fixes
its own unoriented family of parallel lines. -/
-- BEGIN READER three_free_half_turns
theorem three_free_half_turns (p : Torus) :
    alpha (alpha p) = p ∧ beta (beta p) = p ∧ alpha (beta p) = beta (alpha p) ∧
    alpha p ≠ p ∧ beta p ≠ p ∧ alpha (beta p) ≠ p := by
  have shift (a : AddCircle (1 : ℝ)) : a + step ≠ a := by
    intro eq
    exact step_ne (add_left_cancel (show a + step = a + 0 by simpa using eq))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [alpha, add_assoc, step_twice]
  · ext i; fin_cases i <;> simp [beta, add_assoc, step_twice]
  · ext i; fin_cases i <;> simp [alpha, beta, neg_step, add_comm]
  · intro eq
    exact shift (p 0) (congrFun eq 0)
  · intro eq
    exact shift (p 1) (congrFun eq 1)
  · intro eq
    have z := congrFun eq 2
    exact shift (p 2) (by simpa [alpha, beta, neg_step, add_comm] using z)
-- END READER three_free_half_turns

/-- The transverse height at which the second deck transformation reverses
the marked circle after a half-translation in the base coordinate. -/
def quarter : AddCircle (1 : ℝ) := ((1/4 : ℝ) : AddCircle (1 : ℝ))

/-- Follow the lifted central path at fixed x and z to its first return
in the quotient. The endpoint is exactly the beta image of the point at
minus x. Iterating the return restores the original mark. -/
-- BEGIN READER reversing_return
theorem reversing_return (x y : AddCircle (1 : ℝ)) :
    beta ![-x,y,quarter] = ![x,y+step,quarter] ∧
      beta ![x,y,quarter] = ![-x,y+step,quarter] ∧
      (x + x ≠ 0 → -x ≠ x) := by
  have mid : -quarter + step = quarter := by
    change -((1/4 : ℝ) : AddCircle (1 : ℝ)) +
      ((1/2 : ℝ) : AddCircle (1 : ℝ)) = ((1/4 : ℝ) : AddCircle (1 : ℝ))
    rw [← AddCircle.coe_neg, ← AddCircle.coe_add]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [beta, mid]
  · ext i; fin_cases i <;> simp [beta, mid]
  · intro h eq
    exact h (neg_eq_iff_add_eq_zero.mp eq)
-- END READER reversing_return

end RicciFlow.Geometrization.FlatHolonomyAxis

#print axioms RicciFlow.Geometrization.FlatHolonomyAxis.free_group_excludes_tetrahedral
#print axioms RicciFlow.Geometrization.FlatHolonomyAxis.primitive_integral_fixed_axis
#print axioms RicciFlow.Geometrization.FlatHolonomyAxis.three_free_half_turns
#print axioms RicciFlow.Geometrization.FlatHolonomyAxis.reversing_return

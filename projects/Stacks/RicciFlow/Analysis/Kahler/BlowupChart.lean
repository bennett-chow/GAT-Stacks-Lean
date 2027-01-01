/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic

/-!
# The blow-up chart separates lines through the origin

Source: `/threetheorems/complex-geometry/complex-algebraic-geometry/#separate`.

The blow-up of `ℂ²` at the origin is covered by two charts. In the chart used here the
coordinates are `(x, z)` and the blow-down map is

`q(x, z) = (x, x z)`.

The **exceptional line** is `E = {x = 0} = {0} × ℂ`, and `q` sends all of it to the origin.

1. Off `E`, `q` is a holomorphic bijection of `{x ≠ 0}` onto `{x ≠ 0}` with holomorphic
   inverse `(x, y) ↦ (x, y / x)` (`blowupChart_bijOn_invOn`).
2. For a slope `a ∈ ℂ` let `L_a = {y = a x}` be a line through the origin. Its **total
   transform** `q⁻¹(L_a)` is the solution set of `x z = a x`, that is `{z = a} ∪ E`
   (`preimage_line`). Since `x z = a x` factors as `x (z - a) = 0`, it contains all of `E`.
3. The **strict transform** of `L_a` is the closure of `q⁻¹(L_a \ {0})`. Removing the origin
   removes the factor `x`, so `q⁻¹(L_a \ {0}) = {x ≠ 0} × {a}`; its closure is the line
   `{z = a} = ℂ × {a}` (`closure_preimage_line_diff_zero`). It meets `E` only at `(0, a)`
   (`closure_preimage_line_inter_exceptional`): the point of `E` records the slope.
4. Hence strict transforms of lines with different slopes are disjoint
   (`disjoint_closure_preimage_line_diff_zero`), although the lines themselves meet at the
   origin and their total transforms both contain `E`.

The vertical line `x = 0` has no slope `a`; it is seen in the other chart `(w, y) ↦ (w y, y)`.
-/

namespace RicciFlow.Kahler

/-- The blow-up chart `q(x, z) = (x, x z)` from `ℂ²` to `ℂ²`. -/
def blowupChart (p : ℂ × ℂ) : ℂ × ℂ := (p.1, p.1 * p.2)

/-- The inverse `(x, y) ↦ (x, y / x)` of the blow-up chart. It is meaningful for `x ≠ 0`;
at `x = 0` Lean's convention `y / 0 = 0` gives `(0, 0)`, a value that is never used. -/
noncomputable def blowupChartInv (p : ℂ × ℂ) : ℂ × ℂ := (p.1, p.2 / p.1)

/-- **The chart is biholomorphic off the exceptional line.** On `{x ≠ 0}`, `q(x, z) = (x, x z)`
is a bijection onto `{x ≠ 0}`, with inverse `(x, y) ↦ (x, y / x)`, and both maps are
complex differentiable there. The hypothesis `x ≠ 0` is what makes `x z / x = z`,
`x (y / x) = y`, and the quotient `y / x` differentiable. -/
theorem blowupChart_bijOn_invOn :
    Set.BijOn blowupChart {p : ℂ × ℂ | p.1 ≠ 0} {p : ℂ × ℂ | p.1 ≠ 0} ∧
      Set.InvOn blowupChartInv blowupChart {p : ℂ × ℂ | p.1 ≠ 0} {p : ℂ × ℂ | p.1 ≠ 0} ∧
      DifferentiableOn ℂ blowupChart {p : ℂ × ℂ | p.1 ≠ 0} ∧
      DifferentiableOn ℂ blowupChartInv {p : ℂ × ℂ | p.1 ≠ 0} := by
  have hinv : Set.InvOn blowupChartInv blowupChart {p : ℂ × ℂ | p.1 ≠ 0}
      {p : ℂ × ℂ | p.1 ≠ 0} := by
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · simp [blowupChart, blowupChartInv, mul_div_cancel_left₀ _ (show p.1 ≠ 0 from hp)]
    · simp [blowupChart, blowupChartInv, mul_div_cancel₀ _ (show p.1 ≠ 0 from hp)]
  refine ⟨hinv.bijOn (fun p hp => hp) (fun p hp => hp), hinv, ?_, ?_⟩
  · exact differentiableOn_fst.prodMk (differentiableOn_fst.mul differentiableOn_snd)
  · have h : DifferentiableOn ℂ (fun p : ℂ × ℂ => p.2 * p.1⁻¹) {p : ℂ × ℂ | p.1 ≠ 0} :=
      differentiableOn_snd.mul (differentiableOn_fst.inv fun p hp => hp)
    exact differentiableOn_fst.prodMk (h.congr fun p _ => div_eq_mul_inv _ _)

/-- **Total transform.** `q⁻¹(L_a) = {z = a} ∪ E`: the equation `x z = a x` of the pulled-back
line factors as `x (z - a) = 0`, so the total transform contains the exceptional line. -/
theorem preimage_line (a : ℂ) :
    blowupChart ⁻¹' {p : ℂ × ℂ | p.2 = a * p.1} =
      {p : ℂ × ℂ | p.2 = a} ∪ {p : ℂ × ℂ | p.1 = 0} := by
  ext ⟨x, z⟩
  simp only [blowupChart, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inr hx
    · exact Or.inl (mul_left_cancel₀ hx (h.trans (mul_comm a x)))
  · rintro (rfl | rfl)
    · exact mul_comm _ _
    · simp

/-- Removing the origin from `L_a` removes the factor `x`: `q⁻¹(L_a \ {0}) = {x ≠ 0} × {a}`. -/
theorem preimage_line_diff_zero (a : ℂ) :
    blowupChart ⁻¹' ({p : ℂ × ℂ | p.2 = a * p.1} \ {0}) = ({0}ᶜ : Set ℂ) ×ˢ {a} := by
  ext ⟨x, z⟩
  simp only [blowupChart, Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, Prod.mk_eq_zero, Set.mem_prod, Set.mem_compl_iff]
  constructor
  · rintro ⟨h, hne⟩
    have hx : x ≠ 0 := fun hx => hne ⟨hx, by simp [hx]⟩
    exact ⟨hx, mul_left_cancel₀ hx (h.trans (mul_comm a x))⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨mul_comm _ _, fun h => hx h.1⟩

/-- **Strict transform of a line.** The closure of `q⁻¹(L_a \ {0}) = {x ≠ 0} × {a}` is the
whole line `{z = a} = ℂ × {a}`, because `{x ≠ 0}` is dense in `ℂ`. -/
theorem closure_preimage_line_diff_zero (a : ℂ) :
    closure (blowupChart ⁻¹' ({p : ℂ × ℂ | p.2 = a * p.1} \ {0})) =
      {p : ℂ × ℂ | p.2 = a} := by
  rw [preimage_line_diff_zero, closure_prod_eq, closure_compl_singleton, closure_singleton,
    Set.univ_prod]
  rfl

/-- **The strict transform meets the exceptional line in one point.** The strict transform
`{z = a}` of `L_a` meets `E = {x = 0}` exactly at `(0, a)`, so the slope `a` is recorded. -/
theorem closure_preimage_line_inter_exceptional (a : ℂ) :
    closure (blowupChart ⁻¹' ({p : ℂ × ℂ | p.2 = a * p.1} \ {0})) ∩ {p : ℂ × ℂ | p.1 = 0} =
      {((0 : ℂ), a)} := by
  rw [closure_preimage_line_diff_zero]
  ext ⟨x, z⟩
  simp [and_comm]

/-- **The blow-up separates lines.** For distinct slopes `a ≠ b`, the strict transforms
`{z = a}` and `{z = b}` of `L_a` and `L_b` are disjoint. The hypothesis `a ≠ b` is used once:
a common point would have `a = z = b`. -/
theorem disjoint_closure_preimage_line_diff_zero {a b : ℂ} (hab : a ≠ b) :
    Disjoint (closure (blowupChart ⁻¹' ({p : ℂ × ℂ | p.2 = a * p.1} \ {0})))
      (closure (blowupChart ⁻¹' ({p : ℂ × ℂ | p.2 = b * p.1} \ {0}))) := by
  rw [closure_preimage_line_diff_zero, closure_preimage_line_diff_zero]
  exact Set.disjoint_left.2 fun p h1 h2 => hab (h1.symm.trans h2)

end RicciFlow.Kahler

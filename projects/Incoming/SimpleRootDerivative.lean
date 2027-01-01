/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import SimpleRootLocus
import FactorGrowth
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Differentiating a continuous selection at a simple root

Along one coordinate line we use a divided difference in the *root*
variable. It is continuous even at a collision of its arguments.
At a simple root its diagonal value is nonzero.
-/

open Function Polynomial Filter
open scoped Topology

namespace MMPCheck

variable {d : ℕ}

/-- The quotient by z-w is defined on the diagonal by polynomial division.
The induction here is the identity for a product with the root variable. -/
theorem continuous_root_difference (q : Polynomial (MvPolynomial (Fin d) ℂ)) (w : ℂ) :
    ∃ G : ((Fin d → ℂ) × ℂ) → ℂ, Continuous G ∧
      (∀ x z, (atBase q x).eval z - (atBase q x).eval w = (z - w) * G (x, z)) ∧
      ∀ x, G (x, w) = (derivative (atBase q x)).eval w := by
  induction q using Polynomial.induction_on with
  | C a =>
    refine ⟨fun _ => 0, continuous_const, ?_, ?_⟩
    · intro x z
      simp [atBase]
    · intro x
      simp [atBase]
  | add p q hp hq =>
    obtain ⟨G, hc, he, hd⟩ := hp
    obtain ⟨H, hc', he', hd'⟩ := hq
    refine ⟨fun v => G v + H v, hc.add hc', ?_, ?_⟩
    · intro x z
      rw [mul_add, ← he, ← he']
      simp only [atBase, Polynomial.map_add, eval_add]
      ring
    · intro x
      change G (x, w) + H (x, w) = _
      rw [hd, hd']
      simp only [atBase, Polynomial.map_add, derivative_add, eval_add]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    let p := C a * X ^ n
    obtain ⟨G, hc, he, hd⟩ := ih
    refine ⟨fun v => G v * v.2 + (atBase p v.1).eval w,
      (hc.mul continuous_snd).add ((continuous_atBase_eval p w).comp continuous_fst), ?_, ?_⟩
    · intro x z
      rw [mul_add, ← mul_assoc, ← he]
      simp only [p, atBase, Polynomial.map_mul, Polynomial.map_X, eval_mul, eval_X]
      ring
    · intro x
      change G (x, w) * w + (atBase p x).eval w = _
      rw [hd]
      simp only [p, atBase, Polynomial.map_mul, Polynomial.map_X, derivative_mul,
        derivative_X, mul_one, eval_add, eval_mul, eval_X]

private theorem line_eval_differentiable (q : Polynomial (MvPolynomial (Fin d) ℂ))
    (x : Fin d → ℂ) (i : Fin d) (w : ℂ) :
    Differentiable ℂ (fun z => (atBase q (update x i z)).eval w) := by
  unfold atBase
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, eval_add]
    exact hp.add hq
  | monomial n a =>
    obtain ⟨_, h⟩ := coordinate_line_polynomial a
    obtain ⟨p, _, he⟩ := h x i
    simp only [Polynomial.map_monomial, eval_monomial, ← he]
    exact p.differentiable.mul (differentiable_const _)

/-- No continuity or differentiability of the label is assumed away
from the point at which the derivative is being taken. -/
theorem differentiable_root_on_line (q : Polynomial (MvPolynomial (Fin d) ℂ))
    (x : Fin d → ℂ) (i : Fin d) (hs : (atBase q x).Separable)
    (w : ℂ → ℂ) (hw : ContinuousAt w (x i))
    (hr : ∀ z, (atBase q (update x i z)).IsRoot (w z)) :
    DifferentiableAt ℂ w (x i) := by
  let a := x i
  let t := fun z => update x i z
  let f := fun z => (atBase q (t z)).eval (w a)
  have hta : t a = x := update_eq_self i x
  have h0 : (atBase q x).IsRoot (w a) := by
    have h : (atBase q (t a)).IsRoot (w a) := hr a
    rwa [hta] at h
  have hf : f a = 0 := by
    unfold f
    rw [hta]
    exact h0
  have diff : DifferentiableAt ℂ f a := line_eval_differentiable q x i (w a) a
  obtain ⟨G, hG, he, hd⟩ := continuous_root_difference q (w a)
  let g := fun z => G (t z, w z)
  have cg : ContinuousAt g a := by
    have ct : Continuous t := continuous_const.update i continuous_id
    exact hG.continuousAt.comp (ct.continuousAt.prodMk hw)
  have hn : g a ≠ 0 := by
    unfold g
    rw [hta, hd]
    exact hs.eval₂_derivative_ne_zero (RingHom.id ℂ) h0
  have hder : HasDerivAt w (-deriv f a / g a) a := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    have hg := cg.tendsto.mono_left (nhdsWithin_le_nhds (s := ({a} : Set ℂ)ᶜ))
    refine ((hasDerivAt_iff_tendsto_slope.mp diff.hasDerivAt).neg.div hg hn).congr' ?_
    filter_upwards [hg.eventually (eventually_ne_nhds hn)] with z hz
    change -(slope f a z) / g z = slope w a z
    have e : (w z - w a) * g z = -f z := by
      have rz : (atBase q (t z)).eval (w z) = 0 := hr z
      unfold g f
      rw [← he, rz, zero_sub]
    rw [slope_def_field, slope_def_field, hf, sub_zero, ← neg_div, div_right_comm, ← e,
      mul_div_cancel_right₀ _ (show g z ≠ 0 from hz)]
  exact hder.differentiableAt

end MMPCheck

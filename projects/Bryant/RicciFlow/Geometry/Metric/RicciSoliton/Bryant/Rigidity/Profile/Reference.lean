/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.ScalarStability
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.MonotoneContinuity

/-! # The scalar ODE of the four-dimensional Bryant reference

The derivative asymptotics follow directly by applying first-order damping to
`s² B′(s) + 3 / 2`. This uses only convergence of the unscaled slope to zero.
-/

noncomputable section
open Set Filter Topology

namespace BryantBlueprint

/-- The residual of the round four-dimensional steady-soliton scalar equation. -/
def scalarResidual (v p q : ℝ) : ℝ :=
  (1 - v) * q + p + (2 / 3 : ℝ) * (v ^ 2 + v * p + p ^ 2)

/-- Scalar data supplied by the normalized Bryant example in the positive potential coordinate.
The derivative rates and phase matching are consequences of these data. -/
structure ReferenceScalar (B : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 B (Ioi 0)
  range_pos : MapsTo B (Ioi 0) (Ioo 0 1)
  onto : SurjOn B (Ioi 0) (Ioo 0 1)
  slope_neg : ∀ s > 0, deriv B s < 0
  leading : Tendsto (fun s => s * B s) atTop (𝓝 (3 / 2 : ℝ))
  slope_zero : Tendsto (deriv B) atTop (𝓝 0)
  equation : ∀ s > 0, scalarResidual (B s) (deriv B s) (deriv (deriv B) s) = 0

/-- Recover the unscaled limit from a finite limit after multiplication by the argument. -/
theorem tendsto_zero_of_mul_argument {f : ℝ → ℝ} {k : ℝ}
    (h : Tendsto (fun s => s * f s) atTop (𝓝 k)) : Tendsto f atTop (𝓝 0) := by
  have h' := h.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [mul_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  change s * f s * s⁻¹ = f s
  field_simp

namespace ReferenceScalar

variable {B : ℝ → ℝ} (h : ReferenceScalar B)

include h

/-- Strict decrease on positive potential levels. -/
theorem strictAnti : StrictAntiOn B (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi _) h.smooth.continuousOn
    (fun _ hx => h.slope_neg _ (interior_subset hx))

/-- Derivative of the scalar on the positive potential interval. -/
theorem hasDeriv {s : ℝ} (hs : 0 < s) : HasDerivAt B (deriv B s) s :=
  ((h.smooth s hs).contDiffAt (Ioi_mem_nhds hs)).differentiableAt (by decide)
    |>.hasDerivAt

/-- Second derivative of the scalar on the positive potential interval. -/
theorem hasDeriv_slope {s : ℝ} (hs : 0 < s) : HasDerivAt (deriv B) (deriv (deriv B) s) s := by
  have hh : ContDiffOn ℝ 1 (deriv B) (Ioi 0) :=
    h.smooth.deriv_of_isOpen isOpen_Ioi (by decide)
  exact ((hh s hs).contDiffAt (Ioi_mem_nhds hs)).differentiableAt (by decide) |>.hasDerivAt

/-- On the scalar range the chosen restricted inverse is positive. -/
theorem inverse_pos {y : ℝ} (hy : y ∈ Ioo 0 1) : 0 < Function.invFunOn B (Ioi 0) y :=
  h.onto.mapsTo_invFunOn hy

/-- Right inverse equation on exactly the scalar range. -/
theorem value_inverse {y : ℝ} (hy : y ∈ Ioo 0 1) : B (Function.invFunOn B (Ioi 0) y) = y :=
  h.onto.rightInvOn_invFunOn hy

/-- Differential of the restricted inverse on the open scalar interval. -/
theorem hasDeriv_inverse {y : ℝ} (hy : y ∈ Ioo 0 1) :
    HasDerivAt (Function.invFunOn B (Ioi 0)) (deriv B (Function.invFunOn B (Ioi 0) y))⁻¹ y := by
  let I := Function.invFunOn B (Ioi 0)
  have ha : AntitoneOn I (Ioo 0 1) := by
    intro v hv w hw hvw
    by_contra! hn
    have h' := h.strictAnti (h.inverse_pos hv) (h.inverse_pos hw) hn
    rw [h.value_inverse hv, h.value_inverse hw] at h'
    exact hvw.not_gt h'
  have him : I '' Ioo 0 1 = Ioi 0 := by
    ext s
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact h.inverse_pos hv
    · intro hs
      exact ⟨B s, h.range_pos hs, h.strictAnti.injOn.leftInvOn_invFunOn hs⟩
  have hcont : ContinuousAt I y := by
    apply continuousAt_of_monotoneOn_of_image_mem_nhds (β := ℝᵒᵈ) ha.dual_right
      (isOpen_Ioo.mem_nhds hy)
    change I '' Ioo 0 1 ∈ 𝓝 (I y)
    rw [him]
    exact Ioi_mem_nhds (h.inverse_pos hy)
  apply HasDerivAt.of_local_left_inverse hcont (h.hasDeriv (h.inverse_pos hy))
    (h.slope_neg _ (h.inverse_pos hy)).ne
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using h.value_inverse hz

/-- A positive scalar tending to zero corresponds to potential tending to infinity. -/
theorem inverse_atTop {F : ℝ → ℝ} (hF : Tendsto F atTop (𝓝 0))
    (hr : ∀ᶠ s in atTop, F s ∈ Ioo 0 1) :
    Tendsto (fun s => Function.invFunOn B (Ioi 0) (F s)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  let A := max K 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [hr, hF.eventually (gt_mem_nhds (h.range_pos hA).1)] with s hs hl
  have horder : A ≤ Function.invFunOn B (Ioi 0) (F s) := by
    by_contra! hh
    have hh' := h.strictAnti (h.inverse_pos hs) hA hh
    rw [h.value_inverse hs] at hh'
    exact hl.not_gt hh'
  exact (le_max_left _ _).trans horder

/-- Both weighted derivative limits of the Bryant scalar profile. -/
theorem weighted_derivative_limits :
    Tendsto (fun s => s ^ 2 * deriv B s) atTop (𝓝 (-(3 / 2 : ℝ))) ∧
    Tendsto (fun s => s ^ 2 * deriv (deriv B) s) atTop (𝓝 0) := by
  let p := deriv B
  let A := fun s => (1 + 2 / 3 * B s + 2 / 3 * p s) / (1 - B s)
  let d := fun s => -(2 / 3 : ℝ) * (s * B s) ^ 2 / (1 - B s)
  have hB := tendsto_zero_of_mul_argument h.leading
  have hA : Tendsto A atTop (𝓝 1) := by
    have ha := (((tendsto_const_nhds (x := (1 : ℝ))).add (hB.const_mul (2 / 3 : ℝ))).add
      (h.slope_zero.const_mul (2 / 3 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hB) (by norm_num)
    simpa [A, p, Pi.div_def] using ha
  have hd : Tendsto d atTop (𝓝 (-(3 / 2 : ℝ))) := by
    convert ((h.leading.pow 2).const_mul (-(2 / 3 : ℝ))).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub hB) (by norm_num) using 1
    norm_num [d]
  have hsys (s : ℝ) (hs : 0 < s) :
      s ^ 2 * deriv p s = -A s * (s ^ 2 * p s) + d s := by
    have hden : 1 - B s ≠ 0 := (sub_pos.mpr (h.range_pos hs).2).ne'
    have hODE := h.equation s hs
    change (1-B s) * deriv p s + p s + (2 / 3 : ℝ) * (B s ^ 2 + B s * p s + p s ^ 2) = 0 at hODE
    dsimp only [A, d]
    field_simp [hden]
    linear_combination 3 * hODE
  let a := fun s : ℝ => A s - 2 / s
  let e := fun s : ℝ => d s + a s * (3 / 2)
  let u := fun s : ℝ => s ^ 2 * p s + (3 / 2)
  have ha : Tendsto a atTop (𝓝 1) := by
    simpa [a, div_eq_mul_inv] using hA.sub ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2)
  have he : Tendsto e atTop (𝓝 0) := by
    convert hd.add (ha.mul_const (3 / 2 : ℝ)) using 1
    norm_num [e]
  have hde (s : ℝ) (hs : 0 < s) : HasDerivAt u (-a s * u s + e s) s := by
    have hpd := (((hasDerivAt_id s).pow 2).mul (h.hasDeriv_slope hs)).add_const (3 / 2 : ℝ)
    convert hpd using 1
    · rfl
    · change -a s * u s + e s = 2 * s ^ 1 * 1 * p s + s ^ 2 * deriv p s
      rw [hsys s hs]
      dsimp [a, e, u]
      field_simp
      ring
  have hlarge := ha.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and hlarge)
  have hu : Tendsto u atTop (𝓝 0) := ODEComparison.tendsto_zero_of_uniform_damping
    (T := T) (by norm_num : 0 < (1 / 2 : ℝ)) (fun s hs => hde s (hT s hs).1)
    (fun s hs => (hT s hs).2.le) he
  have hp : Tendsto (fun s => s ^ 2 * p s) atTop (𝓝 (-(3 / 2 : ℝ))) := by
    simpa [u] using hu.sub_const (3 / 2 : ℝ)
  refine ⟨hp, ?_⟩
  have hlim := (hA.neg.mul hp).add hd
  apply (by simpa using hlim : Tendsto (fun s => -A s * (s ^ 2 * p s) + d s) atTop (𝓝 0)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs using (hsys s hs).symm

end ReferenceScalar

end BryantBlueprint

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedInnerCutoffCost

/-! # Scalar cutoff derivatives at the closed joining values -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- At the last point of a constant left-hand interval the first two derivatives
still vanish, by continuity of the derivatives from inside the interval. -/
theorem signed_scalar_derivatives_on_constant_tail {h : ℝ → ℝ} {b a : ℝ}
    (hh : ContDiff ℝ ∞ h) (ht : ∀ s ≤ b, h s = a) :
    ∀ s ≤ b, deriv h s = 0 ∧ deriv (deriv h) s = 0 := by
  have h₁ := (contDiff_infty_iff_deriv.mp hh).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  have hf : EqOn (deriv h) (fun _ => 0) (Iio b) := by
    intro s hs
    have he : h =ᶠ[𝓝 s] fun _ => a := (eventually_lt_nhds hs).mono fun y hy => ht y hy.le
    rw [he.deriv_eq]
    simp
  have hf' : EqOn (deriv (deriv h)) (fun _ => 0) (Iio b) := by
    intro s hs
    have he : deriv h =ᶠ[𝓝 s] fun _ => 0 := (eventually_lt_nhds hs).mono fun _ hy => hf hy
    rw [he.deriv_eq]
    simp
  have h₁' : EqOn (deriv h) (fun _ => 0) (Iic b) := by
    simpa only [closure_Iio] using hf.closure h₁.continuous continuous_const
  have h₂' : EqOn (deriv (deriv h)) (fun _ => 0) (Iic b) := by
    simpa only [closure_Iio] using hf'.closure h₂.continuous continuous_const
  exact fun _ hs => ⟨h₁' hs,h₂' hs⟩

/-- On S≤3 the cutoff is one with vanishing first and second derivatives,
including exactly at the joining point. The scalar-density correction thus
contains only the derivative of the power multiplier on 2≤S≤3. -/
theorem signed_scalar_cutoff_left_jets :
    let χ := fun s : ℝ => Real.smoothTransition (4-s)
    ∀ s ≤ 3, χ s = 1 ∧ deriv χ s = 0 ∧ deriv (deriv χ) s = 0 := by
  intro χ
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have he (s : ℝ) (hs : s ≤ 3) : χ s = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  exact fun s hs => ⟨he s hs,signed_scalar_derivatives_on_constant_tail hχ he s hs⟩

/-- Both switches are constant on S≤2, so all differentiated costs vanish exactly. -/
theorem signed_scalar_cost_on_constant_band {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hlow : ∀ s ≤ 2, h s = 1) {s : ℝ} (hs : s ≤ 2) (U L H Z : ℝ) :
    let χ := fun v : ℝ => Real.smoothTransition (4-v)
    (χ s * U + (1 - χ s) * L) * (deriv h s * H + deriv (deriv h) s * Z) +
      (U - L) * (h s * deriv χ s * H + (h s * deriv (deriv χ) s +
        2 * deriv h s * deriv χ s) * Z) = 0 := by
  intro χ
  obtain ⟨h₁,h₂⟩ := signed_scalar_derivatives_on_constant_tail hh hlow s hs
  obtain ⟨_,h₃,h₄⟩ := signed_scalar_cutoff_left_jets s (hs.trans (by norm_num))
  change deriv χ s = 0 at h₃
  change deriv (deriv χ) s = 0 at h₄
  simp only [h₁,h₂,h₃,h₄,mul_zero,zero_mul,add_zero]

end RicciFlow.VolumeDichotomy

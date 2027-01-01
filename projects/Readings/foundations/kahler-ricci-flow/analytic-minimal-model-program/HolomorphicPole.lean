/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.FlatDual
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The logarithm of the norm of holomorphic defining equations

On a regular disk, project the vector of equations onto its value
at the center. The logarithm of that scalar projection is harmonic
and touches the logarithm of the norm from below.
-/

open Filter InnerProductSpace Laplacian
open scoped Topology InnerProductSpace

namespace Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The entire negative contribution to the Laplacian of the log
squared norm comes from the local weight. -/
theorem laplacian_log_section_ge {s : ℂ → H} {φ g : ℂ → ℝ} (hs : AnalyticAt ℂ s 0)
    (hn : s 0 ≠ 0) (hφ : ContDiffAt ℝ 2 φ 0)
    (eq : ∀ᶠ z in 𝓝 0, g z = Real.log (‖s z‖ ^ 2) - φ z) :
    ContDiffAt ℝ 2 g 0 ∧ -(Δ φ 0) ≤ Δ g 0 := by
  have pos : 0 < ‖s 0‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn) _
  have smooth : ContDiffAt ℝ 2 s 0 := hs.contDiffAt.restrict_scalars ℝ
  have hg : ContDiffAt ℝ 2 g 0 :=
    (((smooth.norm_sq ℂ).log pos.ne').sub hφ).congr_of_eventuallyEq eq
  let a := fun z => ⟪s 0, s z⟫_ℂ
  have ha : AnalyticAt ℂ a 0 := ((innerSL ℂ (s 0)).analyticAt _).comp hs
  have he : ‖a 0‖ = ‖s 0‖ ^ 2 := norm_inner_self_sq _
  have hne : a 0 ≠ 0 := norm_pos_iff.mp (he.symm ▸ pos)
  let u : ℂ → ℝ := (2 : ℝ) • (fun z => Real.log ‖a z‖)
  have hu : HarmonicAt u 0 := (ha.harmonicAt_log_norm hne).const_smul
  have peak : IsLocalMax (u - φ - g) 0 := by
    filter_upwards [ha.continuousAt.eventually_ne hne, eq] with z hz hz'
    have l := Real.log_le_log (pow_pos (norm_pos_iff.mpr hz) 2)
      (flat_component_le (s 0) (s z))
    have pn : 0 < ‖s z‖ ^ 2 := by
      exact pos_of_mul_pos_right ((pow_pos (norm_pos_iff.mpr hz) 2).trans_le
        (flat_component_le (s 0) (s z))) pos.le
    change Real.log (‖a z‖ ^ 2) ≤ _ at l
    rw [Real.log_mul pos.ne' pn.ne', Real.log_pow, Nat.cast_ofNat] at l
    change 2 * Real.log ‖a z‖ - φ z - g z ≤ 2 * Real.log ‖a 0‖ - φ 0 - g 0
    rw [hz', eq.self_of_nhds, he]
    linarith
  have hdiff : ContDiffAt ℝ 2 (u - φ) 0 := hu.1.sub hφ
  have ht := peak.complex_laplacian_nonpos ((hu.1.sub hφ).sub hg)
  rw [hdiff.laplacian_sub hg, hu.1.laplacian_sub hφ, hu.2.eq_of_nhds,
    Pi.zero_apply] at ht
  exact ⟨hg, by linarith⟩

end Complex

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.ExtendedOpenParabolic
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
/-! # Curvature on a full extended ordinary parabolic neighborhood
Cofinal bounds at finite radii give the exact inverse-square bound, zero at
infinity, in every atlas chart. This is an input to corrected III Lem_tdrrm(g).
-/
set_option autoImplicit false
open Set
open scoped ENNReal
universe u
namespace RicciFlow.Geometry.RicciFlowSpacetime
variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
  (𝓢 : RicciFlowSpacetime I 𝓜)
/-- Cofinal finite-radius curvature bounds give the full inverse-square bound,
including the exact zero bound at infinite radius, in every atlas chart. -/
theorem rmBoundedOn_extendedOpenParabolicNbhd (x : 𝓜) {L : ℝ≥0∞} {Tp : ℝ}
    (hL : 0 < L) (hp : 0 < Tp) (hpL : ENNReal.ofReal Tp ≤ L ^ (2 : ℕ))
    (hRm : ∀ r : ℝ, 0 < r → ENNReal.ofReal r < L →
      𝓢.RmBoundedOn (𝓢.openParabolicNbhd x r (r ^ 2) (min (r ^ 2) Tp))
        ((r ^ 2)⁻¹)) :
    𝓢.RmBoundedOn (𝓢.extendedOpenParabolicNbhd x L Tp) ((L ^ (2 : ℕ))⁻¹).toReal := by
  intro φ hφ p hz
  let c := DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm 0 (φ.metric p.2) p.1
  change c ≤ ((L ^ (2 : ℕ))⁻¹).toReal
  by_contra hn
  have hc : ((L ^ (2 : ℕ))⁻¹).toReal < c := lt_of_not_ge hn
  have hc0 : 0 < c := ENNReal.toReal_nonneg.trans_lt hc
  have hfinite : (L ^ (2 : ℕ))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (pow_ne_zero 2 hL.ne')
  have henc : (L ^ (2 : ℕ))⁻¹ < ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff hc0).mpr hc
  have hinv : ENNReal.ofReal c⁻¹ < L ^ (2 : ℕ) := by
    rw [ENNReal.ofReal_inv_of_pos hc0]
    simpa only [inv_inv] using ENNReal.inv_lt_inv' henc
  have hsqrt : ENNReal.ofReal (Real.sqrt c⁻¹) < L := by
    by_cases htop : L = ∞
    · rw [htop]; exact ENNReal.ofReal_lt_top
    · have hl := ENNReal.toReal_pos hL.ne' htop
      have he : ENNReal.ofReal (L.toReal ^ 2) = L ^ (2 : ℕ) := by
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]
      have hi : c⁻¹ < L.toReal ^ 2 :=
        (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hl)).mp (hinv.trans_eq he.symm)
      exact (ENNReal.ofReal_lt_iff_lt_toReal (Real.sqrt_nonneg _) htop).mpr
        ((Real.sqrt_lt' hl).mpr hi)
  rw [𝓢.extendedOpenParabolicNbhd_eq_iUnion_gt x hL hp hpL hsqrt] at hz
  simp only [mem_iUnion, exists_prop] at hz
  obtain ⟨r, hr, hrL, hz⟩ := hz
  have hr0 : 0 < r := (le_max_left _ _).trans_lt hr
  have hsqr : c⁻¹ < r ^ 2 := Real.lt_sq_of_sqrt_lt ((le_max_right _ _).trans_lt hr)
  have hcb : c ≤ (r ^ 2)⁻¹ := hRm r hr0 hrL φ hφ p hz
  have hrc : r ^ 2 ≤ c⁻¹ := (inv_le_inv₀ (inv_pos.mpr hc0) (sq_pos_of_pos hr0)).mp
    (by simpa only [inv_inv] using hcb)
  exact (not_lt_of_ge hrc) hsqr

end RicciFlow.Geometry.RicciFlowSpacetime

/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.DirichletIdentity
import RicciFlow.Analysis.Gaussian.MehlerFisher
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The generator applied to actual Gaussian entropy -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A positive lower bound and bounded differential supply Fisher integrability. -/
theorem integrable_fisherDensity {h : E → ℝ} (hh : ContDiff ℝ 1 h) {ε D : ℝ}
    (hε : 0 < ε) (hpos : ∀ x, ε ≤ h x) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D) :
    Integrable (fisherDensity h) (stdGaussian E) := by
  have hD0 : 0 ≤ D := (norm_nonneg (fderiv ℝ h 0)).trans (hD 0)
  have hc : Continuous (fisherDensity h) :=
    ((hh.continuous_fderiv (by simp)).norm.pow 2).div hh.continuous
      (fun x => (hε.trans_le (hpos x)).ne')
  apply (integrable_const (D ^ 2 / ε)).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [fisherDensity, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sq_nonneg _) (hε.trans_le (hpos x)).le)]
    exact div_le_div₀ (sq_nonneg _) ((sq_le_sq₀ (norm_nonneg _) hD0).mpr (hD x))
      hε (hpos x)

/-- The actual Ornstein--Uhlenbeck generator dissipates entropy at exactly
minus the actual Fisher information, with all left-side integrability supplied. -/
theorem integral_ornsteinUhlenbeck_entropy {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    {ε B D H : ℝ} (hε : 0 < ε) (hpos : ∀ x, ε ≤ h x)
    (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H) :
    Integrable (fun x => ornsteinUhlenbeck h x * (1 + Real.log (h x))) (stdGaussian E) ∧
      (∫ x, ornsteinUhlenbeck h x * (1 + Real.log (h x)) ∂stdGaussian E) =
        -∫ x, fisherDensity h x ∂stdGaussian E := by
  have h1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hp (x) : 0 < h x := hε.trans_le (hpos x)
  let k (x : E) := 1 + Real.log (h x)
  have hk : ContDiff ℝ 1 k := contDiff_const.add (h1.log (fun x => (hp x).ne'))
  have hkB (x : E) : ‖k x‖ ≤ 1 + max |Real.log ε| |Real.log B| := by
    have hleB : h x ≤ B := (le_abs_self _).trans (hB x)
    have hlog : |Real.log (h x)| ≤ max |Real.log ε| |Real.log B| :=
      abs_le_max_abs_abs (Real.log_le_log hε (hpos x)) (Real.log_le_log (hp x) hleB)
    apply (norm_add_le (1 : ℝ) (Real.log (h x))).trans
    simpa only [norm_one, Real.norm_eq_abs] using add_le_add_right hlog 1
  have hkd (x : E) : fderiv ℝ k x = (h x)⁻¹ • fderiv ℝ h x := by
    dsimp only [k]
    rw [fderiv_const_add]
    exact ((h1.differentiable (by simp) x).hasFDerivAt.log (hp x).ne').fderiv
  have hkD (x : E) : ‖fderiv ℝ k x‖ ≤ D / ε := by
    rw [hkd, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp x))]
    have hi : (h x)⁻¹ ≤ ε⁻¹ := inv_anti₀ hε (hpos x)
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul hi (hD x) (norm_nonneg _) (inv_nonneg.mpr hε.le)
  have hi := integral_ornsteinUhlenbeck_mul hh hk hkB hD hH hkD
  refine ⟨hi.1, ?_⟩
  convert hi.2 using 1
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    rw [fisherDensity, (stdOrthonormalBasis ℝ E).norm_dual]
    simp_rw [hkd, smul_apply, smul_eq_mul]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring

end RicciFlow.Analysis.Gaussian

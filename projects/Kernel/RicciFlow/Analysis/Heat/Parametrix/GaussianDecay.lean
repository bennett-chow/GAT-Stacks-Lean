/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.GaussianAnnulus

/-!
# Quantitative absorption of time powers by positive-phase Gaussian decay

The constant is chosen for fixed exponents, positive phase and bounded time
horizon. Every real prefactor power is allowed, including the residual's inverse
time gap. The proof uses the actual continuous causal Gaussian on a compact interval.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set
open scoped ContDiff Topology
namespace HeatParametrix

/-- Positive-phase Gaussian decay absorbs any prescribed real time power on a
bounded positive-gap interval. The constant precedes the gap. -/
theorem exists_rpow_mul_exp_neg_div_le {c : ℝ} (hc : 0 < c) (a b H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ H →
      h ^ a * Real.exp (-c / h) ≤ C * h ^ b := by
  let F : ℝ × ℝ → ℝ := {z : ℝ × ℝ | 0 < z.2}.indicator
    (fun z => z.2 ^ (a - b) * Real.exp (-c / z.2) * 1)
  have hF : ContDiff ℝ 0 F := by
    apply contDiffOn_univ.mp
    exact contDiffOn_causal_gaussian_of_phase_lower_bound isOpen_univ
      (contDiffOn_const (c := c)) (contDiffOn_const (c := (1 : ℝ))) hc
      (fun _ _ _ => le_rfl) (a - b)
  have hFc : Continuous (fun h : ℝ => F (0, h)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) H)).exists_bound_of_continuousOn
    hFc.continuousOn
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro h hh hH
  have hb : h ^ (a - b) * Real.exp (-c / h) ≤ max 0 C := by
    have hi := hC h ⟨hh.le, hH⟩
    simp only [F, indicator_of_mem (show (0, h) ∈ {z : ℝ × ℝ | 0 < z.2} from hh),
      mul_one, Real.norm_eq_abs] at hi
    exact (le_abs_self _).trans (hi.trans (le_max_right _ _))
  calc
    _ = (h ^ (a - b) * Real.exp (-c / h)) * h ^ b := by
      rw [Real.rpow_sub hh]
      field_simp
    _ ≤ max 0 C * h ^ b := mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos hh _).le

end HeatParametrix

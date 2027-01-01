/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ParabolicDilation
import RicciFlow.Analysis.Calculus.LinearJetComposition
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Input phase and amplitude jets under the actual parabolic dilation -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
open RicciFlow.Analysis.Calculus
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounded amplitude jets remain bounded after a positive parabolic contraction. -/
theorem parabolic_amplitude_jet_bound {U : Set ((E × ℝ) × ℝ)} (hU : IsOpen U)
    {A : ((E × ℝ) × ℝ) → ℝ} {q i : ℕ} (hA : ContDiffOn ℝ q A U)
    {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {x : (E × ℝ) × ℝ}
    (hx : parabolicDilation h x ∈ U) (hi : i ≤ q) {M : ℝ} (hM : 0 ≤ M)
    (hjet : ‖iteratedFDeriv ℝ i A (parabolicDilation h x)‖ ≤ M) :
    ‖iteratedFDeriv ℝ i (A ∘ parabolicDilation h) x‖ ≤ M := by
  have ht : ‖parabolicDilation (E := E) h‖ ≤ 1 :=
    (norm_parabolicDilation_le hh h1).trans ((Real.sqrt_le_one).mpr h1)
  have hp : ‖parabolicDilation (E := E) h‖ ^ i ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) ht
  exact (norm_iteratedFDeriv_comp_clm_on _ hU hA hx hi).trans
    ((mul_le_mul_of_nonneg_right hjet (pow_nonneg (norm_nonneg _) i)).trans
      (mul_le_of_le_one_right hM hp))

/-- A square-root first phase jet and bounded higher phase jets become
normalized jets growing only linearly in the rescaled phase. -/
theorem parabolic_phase_jet_bound {U : Set ((E × ℝ) × ℝ)} (hU : IsOpen U)
    {S : ((E × ℝ) × ℝ) → ℝ} {q i : ℕ} (hS : ContDiffOn ℝ q S U)
    {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {x : (E × ℝ) × ℝ}
    (hx : parabolicDilation h x ∈ U) (hi : 1 ≤ i) (hiq : i ≤ q)
    (hS0 : 0 ≤ S (parabolicDilation h x)) {M : ℝ} (hM : 0 ≤ M)
    (hfirst : ‖iteratedFDeriv ℝ 1 S (parabolicDilation h x)‖ ≤
      M * Real.sqrt (S (parabolicDilation h x)))
    (hjets : ∀ j, 2 ≤ j → j ≤ q → ‖iteratedFDeriv ℝ j S (parabolicDilation h x)‖ ≤ M) :
    ‖iteratedFDeriv ℝ i (fun z => S (parabolicDilation h z) / h) x‖ ≤
      M * (1 + S (parabolicDilation h x) / h) := by
  let T := parabolicDilation (E := E) h
  have hc : ContDiffAt ℝ i (S ∘ T) x :=
    ((hS.contDiffAt (hU.mem_nhds hx)).comp x T.contDiff.contDiffAt).of_le
      (by exact_mod_cast hiq)
  have he : (fun z => S (T z) / h) = h⁻¹ • (S ∘ T) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, div_eq_mul_inv, mul_comm]
  rw [he, iteratedFDeriv_const_smul_apply hc, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hh)]
  have hb := norm_iteratedFDeriv_comp_clm_on T hU hS hx hiq
  apply (mul_le_mul_of_nonneg_left hb (inv_pos.mpr hh).le).trans
  by_cases hi1 : i = 1
  · subst i
    rw [pow_one]
    have hroot : Real.sqrt (S (T x)) * Real.sqrt h ≤ h + S (T x) := by
      have ha := Real.sq_sqrt hS0
      have hb := Real.sq_sqrt hh.le
      have hs := sq_nonneg (Real.sqrt (S (T x)) - Real.sqrt h)
      nlinarith
    have hb' : ‖iteratedFDeriv ℝ 1 S (T x)‖ * ‖T‖ ≤ M * (h + S (T x)) := by
      calc
        _ ≤ (M * Real.sqrt (S (T x))) * Real.sqrt h :=
          mul_le_mul hfirst (norm_parabolicDilation_le hh h1) (norm_nonneg _) (by positivity)
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hroot hM]
    have hs := mul_le_mul_of_nonneg_left hb' (inv_pos.mpr hh).le
    convert hs using 1
    field_simp
    rfl
  · have hi2 : 2 ≤ i := by omega
    have hp := parabolicDilation_pow_le_gap (E := E) hh h1 hi2
    have hb' : ‖iteratedFDeriv ℝ i S (T x)‖ * ‖T‖ ^ i ≤ M * h :=
      mul_le_mul (hjets i hi2 hiq) hp (pow_nonneg (norm_nonneg _) i) hM
    have hs := mul_le_mul_of_nonneg_left hb' (inv_pos.mpr hh).le
    have he' : h⁻¹ * (M * h) = M := by field_simp
    rw [he'] at hs
    exact hs.trans (by nlinarith [div_nonneg hS0 hh.le])

end HeatParametrix

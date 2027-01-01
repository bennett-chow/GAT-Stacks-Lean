/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! # One-dimensional profile of the potential cutoff -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy

def potentialCutoffProfile (χ : ℝ → ℝ) (a b L z : ℝ) : ℝ := (a*z+b) * χ (z/L)

/-- First derivative, including the error from cutting off the affine potential. -/
theorem potentialCutoffProfile_deriv {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (a b L z : ℝ) :
    deriv (potentialCutoffProfile χ a b L) z =
      a * χ (z/L) + (a*z+b) * deriv χ (z/L)/L := by
  have hu := (((hasDerivAt_id z).const_mul a).add_const b).mul
    (((hχ.differentiable (by simp) (z/L)).hasDerivAt).comp z ((hasDerivAt_id z).div_const L))
  change deriv (fun w => (a*w+b)*χ (w/L)) z = _
  exact hu.deriv.trans (by simp only [id_eq, Function.comp_apply]; ring)

/-- Second derivative of the same profile. -/
theorem potentialCutoffProfile_second {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (a b L z : ℝ) :
    deriv (deriv (potentialCutoffProfile χ a b L)) z =
      2*a*deriv χ (z/L)/L + (a*z+b)*deriv (deriv χ) (z/L)/L^2 := by
  have hd := (contDiff_infty_iff_deriv.mp hχ).2
  have hlin := ((hasDerivAt_id z).const_mul a).add_const b
  have hc := ((hχ.differentiable (by simp) (z/L)).hasDerivAt).comp z
    ((hasDerivAt_id z).div_const L)
  have hc' := ((hd.differentiable (by simp) (z/L)).hasDerivAt).comp z
    ((hasDerivAt_id z).div_const L)
  have he : deriv (potentialCutoffProfile χ a b L) =
      fun w => a * χ (w/L) + (a*w+b) * deriv χ (w/L)/L :=
    funext (potentialCutoffProfile_deriv hχ a b L)
  rw [he]
  exact ((hc.const_mul a).add ((hlin.mul hc').div_const L)).deriv.trans
    (by simp only [id_eq, Function.comp_apply]; ring)

/-- A fixed smooth profile with bounded first and second derivatives, identically
one below 1 and identically zero above 2. -/
theorem exists_potential_cutoff_profile :
    ∃ (χ : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ χ ∧ 0 ≤ C ∧ (∀ z, χ z ∈ Icc 0 1) ∧
      (∀ z ≤ 1, χ z = 1) ∧ (∀ z ≥ 2, χ z = 0) ∧
      (∀ z, |deriv χ z| ≤ C ∧ |deriv (deriv χ) z| ≤ C) := by
  let χ := fun z : ℝ => Real.smoothTransition (2-z)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have h1 (z : ℝ) (hz : z ≤ 1) : χ z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h0 (z : ℝ) (hz : 2 ≤ z) : χ z = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hd := (contDiff_infty_iff_deriv.mp hχ).2
  have hd' := (contDiff_infty_iff_deriv.mp hd).2
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (1 : ℝ)) (b := 2)).image
    (hd.continuous.abs.add hd'.continuous.abs)).bddAbove
  refine ⟨χ,max 0 C,hχ,le_max_left _ _,fun _ =>
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,h1,h0,?_⟩
  intro z
  by_cases hz : z ∈ Icc (1 : ℝ) 2
  · have h := (hC ⟨z,hz,rfl⟩).trans (le_max_right 0 C)
    change |deriv χ z| + |deriv (deriv χ) z| ≤ max 0 C at h
    exact ⟨by linarith [abs_nonneg (deriv (deriv χ) z)],by linarith [abs_nonneg (deriv χ z)]⟩
  · have hdloc {c : ℝ} (he : χ =ᶠ[𝓝 z] fun _ => c) : deriv χ z = 0 ∧ deriv (deriv χ) z = 0 := by
      have he' := he.deriv
      have hz' := he'.eq_of_nhds
      have hz'' := he'.deriv.eq_of_nhds
      simpa only [deriv_const',deriv_const] using And.intro hz' hz''
    have hvan : deriv χ z = 0 ∧ deriv (deriv χ) z = 0 := by
      rcases lt_or_ge z 1 with h|h
      · exact hdloc ((gt_mem_nhds h).mono fun w hw => h1 w (le_of_lt hw))
      · have h' : 2 < z := lt_of_not_ge (fun h' => hz ⟨h,h'⟩)
        exact hdloc ((lt_mem_nhds h').mono fun w hw => h0 w (le_of_lt hw))
    simp only [hvan.1,hvan.2,abs_zero,and_self]
    exact le_max_left _ _

end RicciFlow.VolumeDichotomy

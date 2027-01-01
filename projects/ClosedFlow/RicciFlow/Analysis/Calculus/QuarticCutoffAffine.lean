/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.QuarticCutoff
import Mathlib.Topology.Algebra.Support

/-!
# Rescaled quartic profiles and elementary support bounds
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Real
theorem hasDerivAt_quarticCutoffLower_affine (z A w r : ℝ) :
    HasDerivAt (fun x => quarticCutoffLower z ((x-A)/w))
      (deriv (quarticCutoffLower z) ((r - A) / w) / w) r := by
  have hq := ((contDiff_quarticCutoffLower z).differentiable (by simp) ((r - A) / w)).hasDerivAt
  convert hq.comp r (((hasDerivAt_id r).sub_const A).div_const w) using 1
  · rfl
  · ring

theorem deriv_quarticCutoffLower_affine (z A w r : ℝ) :
    deriv (fun x => quarticCutoffLower z ((x-A)/w)) r =
      deriv (quarticCutoffLower z) ((r - A) / w) / w :=
  (hasDerivAt_quarticCutoffLower_affine z A w r).deriv

theorem hasDerivAt_deriv_quarticCutoffLower_affine {z A w r : ℝ}
    (hcontact : (r - A) / w = z) :
    HasDerivAt (deriv (fun x => quarticCutoffLower z ((x-A)/w)))
      ((-4+12*z^2)/w^2) r := by
  rw [show deriv (fun x => quarticCutoffLower z ((x-A)/w)) =
      fun x => deriv (quarticCutoffLower z) ((x-A)/w) / w from
    funext (deriv_quarticCutoffLower_affine z A w)]
  have hq : HasDerivAt (deriv (quarticCutoffLower z)) (-4+12*z^2) ((r - A) / w) := by
    rw [hcontact]
    exact hasDerivAt_deriv_quarticCutoffLower z
  convert (hq.comp r (((hasDerivAt_id r).sub_const A).div_const w)).div_const w using 1
  · rfl
  · ring
end Real

namespace Real
/-- Elementary profile bounds, including the closed temporal endpoints. -/
theorem exp_quarticCutoff_mem_Icc {C a b t A w : ℝ} (hC : 0 ≤ C)
    (ht : t ∈ Icc a b) (d : ℝ) :
    Real.exp (-C*(t-a)) * quarticCutoff ((d-A)/w) ∈ Icc 0 1 := by
  have he : Real.exp (-C*(t-a)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (sub_nonneg.mpr ht.1))
  exact ⟨mul_nonneg (Real.exp_pos _).le (quarticCutoff_mem_Icc _).1,
    by nlinarith [(quarticCutoff_mem_Icc ((d-A)/w)).1,
      (quarticCutoff_mem_Icc ((d-A)/w)).2]⟩

theorem tsupport_quarticCutoff_subset {X : Type*} [TopologicalSpace X]
    {d : X → ℝ} (hd : Continuous d) (q A : ℝ) {w R : ℝ} (hw : 0 < w)
    (hR : A + w < R) :
    tsupport (fun x => q * quarticCutoff ((d x-A)/w)) ⊆ {x | d x < R} := by
  have hsub : tsupport (fun x => q * quarticCutoff ((d x-A)/w)) ⊆
      {x | d x ≤ A + w} := by
    apply closure_minimal _ (isClosed_le hd continuous_const)
    intro x hx
    by_contra hn
    change ¬ d x ≤ A + w at hn
    have hz : 1 ≤ (d x-A)/w := (le_div_iff₀ hw).mpr (by linarith [lt_of_not_ge hn])
    have he : q * quarticCutoff ((d x-A)/w) = 0 := by
      rw [quarticCutoff_eq_zero hz,mul_zero]
    exact hx he
  exact fun x hx => (hsub hx).trans_lt hR
end Real

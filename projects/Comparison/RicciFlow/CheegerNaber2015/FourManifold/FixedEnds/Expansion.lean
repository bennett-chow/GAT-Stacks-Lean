/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckEnds.Affine
import RicciFlow.CheegerNaber2015.FourManifold.NeckMetric.Local

/-! Small affine radial expansions of an arbitrary compact positive interval. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace DifferentialGeometry.FourManifold
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "Id₄" => ContinuousLinearMap.id ℝ V

/-- Increase the radius interval by the same amount at both ends. On the entire compact
interval the first derivative tends to the identity and the second derivative tends
to zero. The size of the admissible expansion may depend on both radii. -/
theorem exists_smooth_annulus_expansion {a b η μ : ℝ} (ha : 0 < a) (hab : a < b)
    (hη : 0 < η) (hμ : 0 < μ) :
    ∃ w l c : ℝ, 0 < w ∧ w < μ ∧ 0 < l ∧ l*a+c = a-w ∧ l*b+c = b+w ∧
      ∃ F : V → V, ContDiff ℝ ∞ F ∧ (∀ x, a ≤ ‖x‖ → F x = (l+c/‖x‖) • x) ∧
        ∀ x, a ≤ ‖x‖ → ‖x‖ ≤ b →
          ‖fderiv ℝ F x - Id₄‖ ≤ η ∧ ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ η := by
  let β : ContDiffBump (0 : V) := ⟨a/2,a,half_pos ha,half_lt_self ha⟩
  let U (x : V) := (1-β x) • (‖x‖⁻¹ • x)
  have hu : ContDiff ℝ ∞ U := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq
      filter_upwards [β.eventuallyEq_one] with z hz
      simp only [U,show β z = 1 from hz,sub_self,zero_smul]
    · exact (contDiffAt_const.sub β.contDiff.contDiffAt).smul
        (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id)
  let H (x : V) := (2/(b-a)) • x - ((a+b)/(b-a)) • U x
  have hH : ContDiff ℝ ∞ H := (contDiff_id.const_smul _).sub (hu.const_smul _)
  let K := closedBall (0 : V) b
  have hK := isCompact_closedBall (0:V) b
  have hdH := hH.fderiv_right (m := ∞) (by simp)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hdH.continuous.continuousOn
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (hdH.fderiv_right (m := 1) (by simp)).continuous.continuousOn
  let k := max 1 (max C B)
  have hk : 0 < k := zero_lt_one.trans_le (le_max_left ..)
  let w := min μ (η / k) / 2
  have hw : 0 < w := half_pos (lt_min hμ (div_pos hη hk))
  have hw' : w < min μ (η/k) := half_lt_self (lt_min hμ (div_pos hη hk))
  have hwk : w*k ≤ η := (le_div_iff₀ hk).mp (hw'.le.trans (min_le_right ..))
  let l := 1+w*(2/(b-a))
  let c := -(w*((a+b)/(b-a)))
  let F (x : V) := x+w • H x
  have hba : 0 < b-a := sub_pos.mpr hab
  refine ⟨w,l,c,hw,hw'.trans_le (min_le_left ..),by dsimp [l]; positivity,?_,?_,F,
    contDiff_id.add (hH.const_smul _),?_,?_⟩
  · dsimp [l,c]; field_simp [hba.ne']; ring
  · dsimp [l,c]; field_simp [hba.ne']; ring
  · intro x hx
    have hβ : β x = 0 := β.zero_of_le_dist (by simpa [β] using hx)
    simp only [F,H,U,hβ,sub_zero,smul_sub,smul_smul]
    rw [← one_smul ℝ x] at ⊢
    simp only [smul_smul,mul_one]
    module
  · intro x _ hx
    have hxK : x ∈ K := by simpa [K] using hx
    have hd (z : V) : fderiv ℝ F z = Id₄ + w • fderiv ℝ H z :=
      (hasFDerivAt_id z |>.add (((hH.differentiable (by simp) z).hasFDerivAt).const_smul w)).fderiv
    have hDxx := (hdH.differentiable (by simp) x).hasFDerivAt
    refine ⟨?_,?_⟩
    · rw [hd,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hw]
      exact (mul_le_mul_of_nonneg_left ((hC x hxK).trans
        ((le_max_left ..).trans (le_max_right ..))) hw.le).trans hwk
    · rw [funext hd]
      have he := (hasFDerivAt_const Id₄ x).add (hDxx.const_smul w)
      erw [he.fderiv,zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos hw]
      exact (mul_le_mul_of_nonneg_left ((hB x hxK).trans
        ((le_max_right ..).trans (le_max_right ..))) hw.le).trans hwk

end DifferentialGeometry.FourManifold

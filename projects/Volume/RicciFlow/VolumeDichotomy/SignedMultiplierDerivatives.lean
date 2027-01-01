/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.AnalyticWeightEstimates

/-! # Derivative bounds for every scalar multiplier allowed in the signed-band lemma -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The manuscript's monotone logarithmic slope bounds every allowed multiplier
and its positive second derivative, including at both joining values 2 and 3. -/
theorem signed_multiplier_derivative_bounds_of_monotone_slope
    {p : ℝ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hpos : ∀ s, 0 < h s)
    (hlow : ∀ s ≤ 2, h s = 1)
    (hmono : MonotoneOn (fun s => -s * deriv h s / h s) (Icc 2 3))
    (htail : ∀ s ≥ 3, -s * deriv h s / h s = p) :
    ∀ s > 0, deriv h s ≤ 0 ∧ |deriv h s| ≤ p*h s/s ∧
      max (deriv (deriv h) s) 0 ≤ (1+p)*|deriv h s|/s ∧
      (3 ≤ s → |deriv h s| = p*h s/s) := by
  let m := fun s => -s*deriv h s/h s
  have hder : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp hh).2
  have hm : ContDiff ℝ ∞ m := (contDiff_id.neg.mul hder).div hh (fun s => (hpos s).ne')
  have hzero : EqOn m (fun _ => 0) (Iio 2) := by
    intro s hs
    have heq : h =ᶠ[𝓝 s] fun _ => (1:ℝ) :=
      (eventually_lt_nhds hs).mono fun t ht => hlow t ht.le
    have hd : deriv h s = 0 := by rw [heq.deriv_eq]; simp
    simp [m,hd]
  have hzero' : EqOn m (fun _ => 0) (Iic 2) := by
    simpa only [closure_Iio] using hzero.closure hm.continuous continuous_const
  have hmTwo : m 2 = 0 := hzero' (Set.mem_Iic.mpr (le_refl (2:ℝ)))
  let k := fun s : ℝ => max 2 (min 3 s)
  have hk : Monotone k := fun _ _ hs => max_le_max_left _ (min_le_min_left _ hs)
  have hmem (s : ℝ) : k s ∈ Icc 2 3 :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hval (s : ℝ) : m s = m (k s) := by
    by_cases hl : s ≤ 2
    · rw [hzero' hl]
      have hklo : k s = 2 := max_eq_left ((min_le_right _ _).trans hl)
      rw [hklo,hmTwo]
    by_cases hr : 3 ≤ s
    · have hkh : k s = 3 := by unfold k; rw [min_eq_left hr,max_eq_right (by norm_num)]
      rw [hkh]; exact (htail s hr).trans (htail 3 le_rfl).symm
    · rw [show k s = s by simp [k,min_eq_right (le_of_not_ge hr),max_eq_right (le_of_not_ge hl)]]
  have hmon : Monotone m := fun s t hst =>
    (hval s).le.trans ((hmono (hmem s) (hmem t) (hk hst)).trans (hval t).ge)
  have hode {s : ℝ} (hs : 0 < s) : ∀ᶠ t in 𝓝 s, deriv h t = -m t * h t/t := by
    filter_upwards [eventually_gt_nhds hs] with t ht
    dsimp only [m]
    field_simp [(hpos t).ne',ht.ne']
  intro s hs
  have hm0 : 0 ≤ m s := by
    rw [hval s,← hmTwo]
    exact hmon (hmem s).1
  have hmp : m s ≤ p := by
    rw [hval s,← htail 3 le_rfl]
    exact hmon (hmem s).2
  have hnow := (hode hs).self_of_nhds
  obtain ⟨hfirst,hsecond⟩ := scalar_multiplier_derivative_bounds hs (hpos s)
    (hh.differentiable (by simp) s) (hm.differentiable (by simp) s) (hode hs)
    hm0 hmp hmon.deriv_nonneg
  have hsign : deriv h s ≤ 0 := by
    rw [hnow]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm0) (hpos s).le) hs.le
  refine ⟨hsign,hfirst,hsecond,?_⟩
  intro h3
  rw [abs_of_nonpos hsign,hnow,show m s = p from htail s h3]
  ring

end RicciFlow.VolumeDichotomy

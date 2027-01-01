/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp

/-!
# Differentiating Banach-valued integrals on a time triangle

A heat potential integrates `H(t, r)` only where `r ≤ t`. Smoothness on a full
rectangle would ask for values outside its natural time domain. This module
extends the integrand by `H(max t r, r)` solely inside the proof and derives the
moving-boundary formula from dominated differentiation and the fundamental
theorem of calculus.

The assumptions concern the applied Banach-valued integrand. For a strongly
continuous evolution family acting on a time-dependent vector, they do not
require continuity in operator norm at the diagonal. The uniform Lipschitz
bound is an explicit domination hypothesis, typically obtained from a generator
estimate on a stronger input space. Only interior time derivatives are asserted.
-/

set_option autoImplicit false

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval NNReal

namespace DifferentialGeometry.Analysis.Integration

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Leibniz differentiation on the triangle `a ≤ r ≤ u ≤ b`.

Joint continuity is required through the diagonal; the partial derivative in
`u` is required only strictly below it at the chosen interior time `t`. A
uniform Lipschitz bound in `u` provides domination, and the derivative section
must be integrable. No derivative of the whole potential is an assumption. -/
theorem triangular_integral_hasDerivAt
    {H : ℝ → ℝ → Y} {D : ℝ → Y} {a b t : ℝ} {C : ℝ≥0}
    (hat : a < t) (htb : t < b)
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
      {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b})
    (hLip : ∀ r ∈ Icc a b, LipschitzOnWith C (fun u => H u r) (Icc r b))
    (hD : IntegrableOn D (Ioc a t))
    (hderiv : ∀ r ∈ Ioo a t, HasDerivAt (fun u => H u r) (D r) t) :
    HasDerivAt (fun u => ∫ r in a..u, H u r)
      (H t t + ∫ r in a..t, D r) t := by
  -- Freeze below the diagonal to obtain a fixed integration domain.
  let F : ℝ → ℝ → Y := fun u r => H (max u r) r
  let G : ℝ → Y := (Ioc a t).indicator D
  have hab : a < b := hat.trans htb
  have hFc (u : ℝ) (hu : u ≤ b) : ContinuousOn (F u) (Icc a b) := by
    apply hH.comp (by fun_prop : ContinuousOn (fun r : ℝ => (max u r, r)) (Icc a b))
    intro r hr
    exact ⟨hr.1, le_max_right u r, max_le hu hr.2⟩
  have hdiag : ContinuousOn (fun r => H r r) (Icc a b) := by
    exact hH.comp (by fun_prop : ContinuousOn (fun r : ℝ => (r, r)) (Icc a b))
      (fun r hr => ⟨hr.1, le_rfl, hr.2⟩)
  have hGmeas : AEStronglyMeasurable G volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr hD.aestronglyMeasurable
  have hfixed := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (F := F) (F' := G) (a := a) (b := b) (bound := fun _ => (C : ℝ))
    (s := Ioo a b) (Ioo_mem_nhds hat htb) ?_ ?_ hGmeas.restrict ?_
    intervalIntegrable_const ?_
  · -- The diagonal correction recovers the moving upper endpoint.
    have hGI : (∫ r in a..b, G r) = ∫ r in a..t, D r := by
      calc
        _ = ∫ r in a..b, (Iic t).indicator D r := by
          apply intervalIntegral.integral_congr_ae
          exact ae_of_all volume fun r hr => by
            have hr' : r ∈ Ioc a b := by simpa [uIoc_of_le hab.le] using hr
            simp only [G, indicator_apply, mem_Ioc, mem_Iic]
            simp [hr'.1]
        _ = _ := intervalIntegral.integral_indicator ⟨hat.le, htb.le⟩
    have hdiagInt : IntervalIntegrable (fun r => H r r) volume b t := by
      apply ContinuousOn.intervalIntegrable
      apply hdiag.mono
      rw [uIcc_of_ge htb.le]
      exact Icc_subset_Icc hat.le le_rfl
    have hdiagDeriv := intervalIntegral.integral_hasDerivAt_right hdiagInt
      (hdiag.mono Ioo_subset_Icc_self |>.stronglyMeasurableAtFilter isOpen_Ioo t ⟨hat, htb⟩)
      (hdiag.continuousAt (Icc_mem_nhds hat htb))
    have hsum := hfixed.2.add hdiagDeriv
    rw [hGI] at hsum
    have hsum' := hsum.congr_deriv (add_comm _ _)
    apply hsum'.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hat htb] with u hu
    have hu' : u ∈ Icc a b := ⟨hu.1.le, hu.2.le⟩
    have hFint : IntervalIntegrable (F u) volume a b :=
      ContinuousOn.intervalIntegrable_of_Icc hab.le (hFc u hu'.2)
    have hFleft : (∫ r in a..u, F u r) = ∫ r in a..u, H u r := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hr' : r ∈ Icc a u := by simpa [uIcc_of_le hu'.1] using hr
      simp only [F, max_eq_left hr'.2]
    have hFright : (∫ r in u..b, F u r) = ∫ r in u..b, H r r := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hr' : r ∈ Icc u b := by simpa [uIcc_of_le hu'.2] using hr
      simp only [F, max_eq_right hr'.1]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hFint.mono_set (by
        rw [uIcc_of_le hu'.1, uIcc_of_le hab.le]
        exact Icc_subset_Icc le_rfl hu'.2))
      (hFint.mono_set (by
        rw [uIcc_of_le hu'.2, uIcc_of_le hab.le]
        exact Icc_subset_Icc hu'.1 le_rfl))
    rw [hFleft, hFright] at hadd
    change (∫ r in a..u, H u r) = (∫ r in a..b, F u r) + ∫ r in b..u, H r r
    rw [← hadd, intervalIntegral.integral_symm b u]
    abel
  · filter_upwards [Ioo_mem_nhds hat htb] with u hu
    have h := (hFc u hu.2.le).aestronglyMeasurable (μ := volume) measurableSet_Icc
    exact h.mono_measure (Measure.restrict_mono
      (by simpa [uIoc_of_le hab.le] using Ioc_subset_Icc_self) le_rfl)
  · exact ContinuousOn.intervalIntegrable_of_Icc hab.le (hFc t htb.le)
  · exact ae_of_all volume fun r hr => by
      have hr' : r ∈ Icc a b := by
        simpa [uIcc_of_le hab.le] using uIoc_subset_uIcc hr
      have hcomp := (hLip r hr').comp
        ((LipschitzWith.id.max_const r).lipschitzOnWith :
          LipschitzOnWith 1 (fun u : ℝ => max u r) (Ioo a b))
        (fun u hu => ⟨le_max_right u r, max_le hu.2.le hr'.2⟩)
      simpa [F, Function.comp_def] using hcomp
  · filter_upwards [volume.ae_ne t] with r hrt hr
    have hr' : r ∈ Ioc a b := by simpa [uIoc_of_le hab.le] using hr
    rcases lt_or_gt_of_ne hrt with hrt | htr
    · have hd := hderiv r ⟨hr'.1, hrt⟩
      have hG : G r = D r := by simp [G, hr'.1, hrt.le]
      rw [hG]
      apply hd.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hrt] with u hu
      simp [F, max_eq_left (show r ≤ u from le_of_lt hu)]
    · have hG : G r = 0 := by simp [G, not_le.mpr htr]
      rw [hG]
      apply (hasDerivAt_const t (H r r)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds htr] with u hu
      simp [F, max_eq_right (show u ≤ r from le_of_lt hu)]

end DifferentialGeometry.Analysis.Integration

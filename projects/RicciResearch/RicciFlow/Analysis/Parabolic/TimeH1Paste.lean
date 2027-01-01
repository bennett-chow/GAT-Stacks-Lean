/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.TimeL2Paste

/-! Pasting time-Sobolev curves whose endpoint values agree. The weak
derivative is the pasted derivative, and the continuous curve agrees with
both original curves through the joining time. -/

noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace RicciFlow.Analysis.Parabolic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b : ℝ}

/-- Join the derivatives of two time-Sobolev curves. Agreement of their traces
at the join is the hypothesis of the right-hand representation theorem. -/
def timeH1Paste (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : timeH1 X a) (v : timeH1 X b) : timeH1 X (a + b) :=
  timeH1.mk u.initial (timeL2Paste ha hb u.deriv v.deriv)

omit [NormedSpace ℝ X] in
theorem timeH1Paste_initial (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : timeH1 X a) (v : timeH1 X b) :
    (timeH1Paste ha hb u v).initial = u.initial :=
  timeH1.initial_mk _ _

omit [NormedSpace ℝ X] in
theorem timeH1Paste_deriv (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : timeH1 X a) (v : timeH1 X b) :
    (timeH1Paste ha hb u v).deriv = timeL2Paste ha hb u.deriv v.deriv :=
  timeH1.deriv_mk _ _

theorem timeH1Paste_left (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : timeH1 X a) (v : timeH1 X b) {t : ℝ} (ht : t ∈ Icc 0 a) :
    (timeH1Paste ha hb u v).toFun t = u.toFun t := by
  have hsub : uIoc (0 : ℝ) t ⊆ Icc 0 a := by
    rw [uIoc_of_le ht.1]
    exact fun _ hs => ⟨hs.1.le, hs.2.trans ht.2⟩
  have hrep := (timeL2Paste_left ha hb u.deriv v.deriv).filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl))
  rw [timeH1.toFun_apply, timeH1.toFun_apply, timeH1Paste_initial, timeH1Paste_deriv]
  rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hrep)]

theorem timeH1Paste_right (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : timeH1 X a) (v : timeH1 X b) (hjoin : v.initial = u.toFun a)
    {t : ℝ} (ht : t ∈ Icc a (a + b)) :
    (timeH1Paste ha hb u v).toFun t = v.toFun (t - a) := by
  have hI : Icc a (a + b) ⊆ Icc (0 : ℝ) (a + b) :=
    fun _ hs => ⟨ha.trans hs.1, hs.2⟩
  have hsub : uIoc a t ⊆ Icc a (a + b) := by
    rw [uIoc_of_le ht.1]
    exact fun _ hs => ⟨hs.1.le, hs.2.trans ht.2⟩
  have hrep := timeL2Paste_right ha hb u.deriv v.deriv
  rw [timeMeasure_restrict_Icc_eq_volume_restrict_Icc hI] at hrep
  have hint : (∫ s in a..t, timeL2Paste ha hb u.deriv v.deriv s) =
      ∫ s in (0 : ℝ)..(t - a), v.deriv s := by
    rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict
      (hrep.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))),
      intervalIntegral.integral_comp_sub_right, sub_self]
  have hdiff := (timeH1Paste ha hb u v).toFun_sub_toFun
    (t₀ := a) (t₁ := t) ⟨ha, le_add_of_nonneg_right hb⟩ (hI ht)
  rw [timeH1Paste_left ha hb u v ⟨ha, le_rfl⟩, ← hjoin] at hdiff
  change (timeH1Paste ha hb u v).toFun t - v.initial =
    ∫ s in a..t, timeL2Paste ha hb u.deriv v.deriv s at hdiff
  rw [hint] at hdiff
  rw [timeH1.toFun_apply]
  exact (sub_eq_iff_eq_add.mp hdiff).trans (add_comm _ _)

/-- The time-L2 representative of the pasted curve is the pasted pair of
representatives, provided the traces match at the join. -/
theorem timeH1Paste_toTimeL2 [CompleteSpace X] (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : timeH1 X a) (v : timeH1 X b) (hjoin : v.initial = u.toFun a) :
    timeH1.toTimeL2 X (a + b) (timeH1Paste ha hb u v) =
      timeL2Paste ha hb (timeH1.toTimeL2 X a u) (timeH1.toTimeL2 X b v) := by
  apply Lp.ext
  have hz := coeFn_ofContinuousOn (timeH1Paste ha hb u v).continuousOn_toFun
  change (fun t => timeH1.toTimeL2 X (a + b) (timeH1Paste ha hb u v) t) =ᵐ[timeMeasure (a + b)]
    (timeH1Paste ha hb u v).toFun at hz
  apply hz.trans
  apply ae_timeMeasure_add ha hb
  · filter_upwards [timeL2Paste_left ha hb (timeH1.toTimeL2 X a u) (timeH1.toTimeL2 X b v),
      coeFn_ofContinuousOn u.continuousOn_toFun,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t hp hu ht
    change timeH1.toTimeL2 X a u t = u.toFun t at hu
    rw [timeH1Paste_left ha hb u v ht, hp, hu]
  · filter_upwards [timeL2Paste_right_shift ha hb (timeH1.toTimeL2 X a u) (timeH1.toTimeL2 X b v),
      coeFn_ofContinuousOn v.continuousOn_toFun,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t hp hv ht
    change timeH1.toTimeL2 X b v t = v.toFun t at hv
    have hat : a + t ∈ Icc a (a + b) := ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
    rw [timeH1Paste_right ha hb u v hjoin hat, add_sub_cancel_left, hp, hv]

end RicciFlow.Analysis.Parabolic

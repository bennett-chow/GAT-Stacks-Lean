/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Lp.FiniteCover
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeMeasureRestrict
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! Pasting square-integrable time fields on adjacent intervals. Values at
the join do not affect the resulting equivalence class. -/

noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace RicciFlow.Analysis.Parabolic

variable {X : Type*} [NormedAddCommGroup X] {a b : ℝ}

private theorem sub_preserving (ha : 0 ≤ a) :
    MeasurePreserving (fun t : ℝ => t - a)
      ((timeMeasure (a + b)).restrict (Icc a (a + b))) (timeMeasure b) := by
  have hI : Icc a (a + b) ⊆ Icc (0 : ℝ) (a + b) :=
    fun _ ht => ⟨ha.trans ht.1, ht.2⟩
  have hf : MeasurePreserving (MeasurableEquiv.addLeft a)
      (timeMeasure ((a + b) - a)) ((timeMeasure (a + b)).restrict (Icc a (a + b))) :=
    measurePreserving_add_right_timeMeasure_restrict hI
  rw [add_sub_cancel_left] at hf
  simpa only [MeasurableEquiv.symm_addLeft, MeasurableEquiv.coe_addLeft,
    add_sub_cancel_left, sub_eq_add_neg, add_comm] using
    MeasurePreserving.symm (MeasurableEquiv.addLeft a) hf

/-- An almost-everywhere property on two adjacent intervals holds on their union,
with the second interval written in its local time coordinate. -/
theorem ae_timeMeasure_add (ha : 0 ≤ a) (hb : 0 ≤ b) {P : ℝ → Prop}
    (hleft : ∀ᵐ t ∂timeMeasure a, P t)
    (hright : ∀ᵐ t ∂timeMeasure b, P (a + t)) :
    ∀ᵐ t ∂timeMeasure (a + b), P t := by
  have hr := (sub_preserving ha).quasiMeasurePreserving.ae hright
  have hI : Icc a (a + b) ⊆ Icc (0 : ℝ) (a + b) :=
    fun _ ht => ⟨ha.trans ht.1, ht.2⟩
  rw [timeMeasure_restrict_Icc_eq_volume_restrict_Icc hI] at hr
  have hcover : Icc (0 : ℝ) (a + b) = Icc 0 a ∪ Icc a (a + b) := by
    ext t
    constructor
    · intro ht
      rcases le_total t a with h | h
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨h, ht.2⟩
    · rintro (ht | ht)
      · exact ⟨ht.1, ht.2.trans (le_add_of_nonneg_right hb)⟩
      · exact ⟨ha.trans ht.1, ht.2⟩
  change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (a + b)), P t
  rw [hcover, ae_restrict_union_iff]
  exact ⟨hleft, by simpa only [add_sub_cancel] using hr⟩

private theorem paste_memLp (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : timeL2 X a) (v : timeL2 X b) :
    MemLp (fun t => if t ≤ a then u t else v (t - a)) 2 (timeMeasure (a + b)) := by
  let S : Bool → Set ℝ := fun i => if i then Icc a (a + b) else Icc 0 a
  apply memLp_of_finite_ae_cover S (by intro i; cases i <;> exact measurableSet_Icc)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    by_cases h : t ≤ a
    · exact mem_iUnion.mpr ⟨false, ht.1, h⟩
    · exact mem_iUnion.mpr ⟨true, (le_of_not_ge h), ht.2⟩
  · intro i
    cases i
    · have hm : (timeMeasure (a + b)).restrict (Icc 0 a) = timeMeasure a := by
        exact timeMeasure_restrict_Icc_eq_volume_restrict_Icc
          (fun _ ht => ⟨ht.1, ht.2.trans (le_add_of_nonneg_right hb)⟩)
      change MemLp _ _ ((timeMeasure (a + b)).restrict (Icc 0 a))
      rw [hm]
      apply MemLp.ae_eq _ (Lp.memLp u)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
      simp only [ite_eq_left ht.2]
    · change MemLp _ _ ((timeMeasure (a + b)).restrict (Icc a (a + b)))
      apply MemLp.ae_eq _ ((Lp.memLp v).comp_measurePreserving (sub_preserving ha))
      filter_upwards [ae_restrict_mem (μ := timeMeasure (a + b)) measurableSet_Icc,
        ae_restrict_of_ae (ae_restrict_of_ae (Measure.ae_ne volume a))] with t ht hne
      simp only [Function.comp_apply, ite_eq_right (not_le.mpr (lt_of_le_of_ne ht.1 (Ne.symm hne)))]

/-- The square-integrable field obtained by joining two adjacent time intervals. -/
def timeL2Paste (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : timeL2 X a) (v : timeL2 X b) : timeL2 X (a + b) :=
  (paste_memLp ha hb u v).toLp (fun t => if t ≤ a then u t else v (t - a))

theorem timeL2Paste_coe (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : timeL2 X a) (v : timeL2 X b) :
    timeL2Paste ha hb u v =ᵐ[timeMeasure (a + b)]
      fun t => if t ≤ a then u t else v (t - a) :=
  MemLp.coeFn_toLp _

theorem timeL2Paste_left (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : timeL2 X a) (v : timeL2 X b) :
    (fun t => timeL2Paste ha hb u v t) =ᵐ[timeMeasure a] fun t => u t := by
  have hle : timeMeasure a ≤ timeMeasure (a + b) := by
    change volume.restrict (Icc 0 a) ≤ volume.restrict (Icc 0 (a + b))
    have hs : Icc (0 : ℝ) a ⊆ Icc 0 (a + b) :=
      fun _ ht => ⟨ht.1, ht.2.trans (le_add_of_nonneg_right hb)⟩
    exact Measure.restrict_mono hs le_rfl
  filter_upwards [(timeL2Paste_coe ha hb u v).filter_mono (ae_mono hle),
    ae_restrict_mem (μ := volume) measurableSet_Icc] with t hp ht
  simpa only [ite_eq_left ht.2] using hp

theorem timeL2Paste_right (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : timeL2 X a) (v : timeL2 X b) :
    (fun t => timeL2Paste ha hb u v t)
      =ᵐ[(timeMeasure (a + b)).restrict (Icc a (a + b))] fun t => v (t - a) := by
  filter_upwards [ae_restrict_of_ae (timeL2Paste_coe ha hb u v),
    ae_restrict_mem (μ := timeMeasure (a + b)) measurableSet_Icc,
    ae_restrict_of_ae (ae_restrict_of_ae (Measure.ae_ne volume a))] with t hp ht hne
  simpa only [ite_eq_right (not_le.mpr (lt_of_le_of_ne ht.1 (Ne.symm hne)))] using hp

/-- The pasted field agrees almost everywhere with the second field in its
own time coordinate. -/
theorem timeL2Paste_right_shift (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : timeL2 X a) (v : timeL2 X b) :
    (fun t => timeL2Paste ha hb u v (a + t)) =ᵐ[timeMeasure b] fun t => v t := by
  have hI : Icc a (a + b) ⊆ Icc (0 : ℝ) (a + b) :=
    fun _ ht => ⟨ha.trans ht.1, ht.2⟩
  have h := (measurePreserving_add_right_timeMeasure_restrict hI).quasiMeasurePreserving.ae_eq_comp
    (timeL2Paste_right ha hb u v)
  simpa only [Function.comp_def, add_sub_cancel_left] using h

/-- Pasting commutes with a fixed bounded linear map. -/
theorem timeL2Paste_compLpL [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ha : 0 ≤ a) (hb : 0 ≤ b) (L : X →L[ℝ] Y)
    (u : timeL2 X a) (v : timeL2 X b) :
    timeL2Paste ha hb (L.compLpL 2 (timeMeasure a) u) (L.compLpL 2 (timeMeasure b) v) =
      L.compLpL 2 (timeMeasure (a + b)) (timeL2Paste ha hb u v) := by
  apply Lp.ext
  have hL := L.coeFn_compLpL (p := 2) (μ := timeMeasure (a + b)) (timeL2Paste ha hb u v)
  apply Filter.EventuallyEq.trans _ hL.symm
  apply ae_timeMeasure_add ha hb
  · filter_upwards [timeL2Paste_left ha hb (L.compLpL 2 (timeMeasure a) u)
      (L.compLpL 2 (timeMeasure b) v), timeL2Paste_left ha hb u v,
      L.coeFn_compLpL (p := 2) (μ := timeMeasure a) u] with t hp hq hLu
    rw [hp, hq, hLu]
  · filter_upwards [timeL2Paste_right_shift ha hb (L.compLpL 2 (timeMeasure a) u)
      (L.compLpL 2 (timeMeasure b) v), timeL2Paste_right_shift ha hb u v,
      L.coeFn_compLpL (p := 2) (μ := timeMeasure b) v] with t hp hq hLv
    rw [hp, hq, hLv]

end RicciFlow.Analysis.Parabolic

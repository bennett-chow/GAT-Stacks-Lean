/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HilbertTriple.ConsumerStatement

/-! The actual signed reflection produces the native dual primitive on the doubled interval.
The endpoint is retained by reflection; no terminal-zero or W-valued lift is assumed. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Pro.HilbertTriple
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Almost-everywhere equality in the actual time measure restricts to every oriented
subinterval, including endpoints and reversed orientation. -/
theorem integral_congr_time_ae {T a b : ℝ} {f g : ℝ → X}
    (h : f =ᵐ[timeMeasure T] g) (ha : a ∈ Icc (0 : ℝ) T)
    (hb : b ∈ Icc (0 : ℝ) T) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  have hs : uIoc a b ⊆ Icc (0 : ℝ) T :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)
  have hr : f =ᵐ[volume.restrict (uIoc a b)] g :=
    h.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
  exact intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hr)

/-- The signed extension has the original integral before the reflecting endpoint. -/
theorem signedReflection_integral_before {T t : ℝ} (g : ℝ → X)
    (ht : t ∈ Icc (0 : ℝ) T) :
    (∫ s in (0 : ℝ)..t, signedRightReflection T g s) = ∫ s in (0 : ℝ)..t, g s := by
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc (0 : ℝ) t := by simpa only [uIcc_of_le ht.1] using hs
  exact signedRightReflection_on g ⟨hs'.1, hs'.2.trans ht.2⟩

/-- Beyond T the derivative has the negative sign dictated by the actual reflection.
The value chosen at T does not change this Lebesgue integral. -/
theorem signedReflection_integral_after {T t : ℝ} (g : ℝ → X)
    (hT : 0 ≤ T) (ht : t ∈ Icc T (2 * T)) :
    (∫ s in T..t, signedRightReflection T g s) =
      -(∫ s in (2 * T - t)..T, g s) := by
  have he : (∫ s in T..t, signedRightReflection T g s) =
      ∫ s in T..t, -g (2 * T - s) := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1
    intro s hs
    have hfull : s ∈ Icc (0 : ℝ) (2 * T) :=
      ⟨hT.trans hs.1.le, hs.2.le.trans ht.2⟩
    simp only [signedRightReflection, indicator_of_mem hfull,
      ite_eq_right (not_le_of_gt hs.1)]
  rw [he, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left]
  congr 2
  ring

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Equality of the actual reflected native primitive with w on the original interval. -/
theorem reflectedDualH1_toFun_before (T : ℝ) (hT : 0 ≤ T)
    (w : timeH1 (V →L[ℝ] ℝ) T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (reflectedDualH1 V T hT w).toFun t = w.toFun t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * T) := ⟨le_rfl, by linarith⟩
  have ht2 : t ∈ Icc (0 : ℝ) (2 * T) := ⟨ht.1, by linarith [ht.2]⟩
  rw [timeH1.toFun_apply, timeH1.toFun_apply, reflectedDualH1_initial]
  congr 1
  exact (integral_congr_time_ae (reflectedDualH1_deriv V T hT w) h0 ht2).trans
    (signedReflection_integral_before w.deriv ht)

/-- Equality on the second half is obtained from the primitive difference identity,
not from an assumed trace or weak-continuity premise. -/
theorem reflectedDualH1_toFun_after (T : ℝ) (hT : 0 ≤ T)
    (w : timeH1 (V →L[ℝ] ℝ) T) {t : ℝ} (ht : t ∈ Icc T (2 * T)) :
    (reflectedDualH1 V T hT w).toFun t = w.toFun (2 * T - t) := by
  let wr := reflectedDualH1 V T hT w
  have hTT : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hT2 : T ∈ Icc (0 : ℝ) (2 * T) := ⟨hT, by linarith⟩
  have ht2 : t ∈ Icc (0 : ℝ) (2 * T) := ⟨hT.trans ht.1, ht.2⟩
  have hr : 2 * T - t ∈ Icc (0 : ℝ) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hwT : wr.toFun T = w.toFun T := reflectedDualH1_toFun_before V T hT w hTT
  have hd := wr.toFun_sub_toFun hT2 ht2
  have hi := integral_congr_time_ae (reflectedDualH1_deriv V T hT w) hT2 ht2
  have hw := w.toFun_sub_toFun hr hTT
  rw [hi, signedReflection_integral_after w.deriv hT ht, ← hw, hwT] at hd
  exact sub_eq_iff_eq_add.mp hd |>.trans (by abel)

/-- The first analytic producer: genuine doubled-interval native H1 reflection. -/
theorem reflection_producer : ReflectionContract V := by
  intro T hT w
  refine ⟨reflectedDualH1 V T hT.le w, reflectedDualH1_initial V T hT.le w, ?_,
    reflectedDualH1_deriv V T hT.le w⟩
  intro t ht
  by_cases hb : t ≤ T
  · rw [ite_eq_left hb]
    exact reflectedDualH1_toFun_before V T hT.le w ⟨ht.1, hb⟩
  · rw [ite_eq_right hb]
    exact reflectedDualH1_toFun_after V T hT.le w ⟨(not_le.mp hb).le, ht.2⟩

end Pro.HilbertTriple

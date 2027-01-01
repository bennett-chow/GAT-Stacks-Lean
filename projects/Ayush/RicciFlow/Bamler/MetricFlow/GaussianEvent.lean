/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! # Gaussian comparison for probabilities of measurable events -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler
/-- Symmetry and absence of atoms give the median of the normalized heat profile. -/
theorem gaussianProfile_zero : gaussianProfile 0 = 1 / 2 := by
  let : NullSingletonClass (gaussianReal 0 2) := nullSingletonClass_gaussianReal (by norm_num)
  have hsym : (gaussianReal 0 2) (Iic (0 : ℝ)) = (gaussianReal 0 2) (Ici (0 : ℝ)) := by
    calc
      _ = ((gaussianReal 0 2).map (fun x : ℝ => -x)) (Iic 0) := by
        rw [gaussianReal_map_neg, neg_zero]
      _ = _ := by
        rw [Measure.map_apply measurable_neg measurableSet_Iic]
        congr 1
        ext x
        simp
  have heq : (gaussianReal 0 2).real (Iic (0 : ℝ)) =
      (gaussianReal 0 2).real (Ioi (0 : ℝ)) := by
    rw [measureReal_def, hsym]
    exact congrArg ENNReal.toReal (measure_congr Ioi_ae_eq_Ici).symm
  have hc := measureReal_compl (μ := gaussianReal 0 2) (s := Iic 0) measurableSet_Iic
  simp only [compl_Iic, measureReal_def, measure_univ, ENNReal.toReal_one] at hc
  change (gaussianReal 0 2).real (Ioi (0 : ℝ)) = 1 - (gaussianReal 0 2).real (Iic 0) at hc
  rw [gaussianProfile, cdf_eq_real]
  linarith
end Bamler

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The exact Gaussian law transports a lower profile bound between terminal points. -/
theorem gaussianProfile_sub_dist_le_integral (F : MetricFlow I)
    (s t : I) (hst : s < t) {u : F.Slice s → ℝ}
    (hu : Measurable u) (hbound : ∀ z, u z ∈ Icc (0 : ℝ) 1)
    (x y : F.Slice t) {a : ℝ}
    (ha : gaussianProfile a ≤ ∫ z, u z ∂F.kernel s t hst.le x) :
    gaussianProfile (a - dist x y / Real.sqrt ((t : ℝ) - s)) ≤
      ∫ z, u z ∂F.kernel s t hst.le y := by
  have hd : 0 ≤ dist x y / Real.sqrt ((t : ℝ) - s) := by positivity
  rcases F.gaussian_regularization s t hst 0 u hu hbound (by simp) with
    ⟨c, hc⟩ | ⟨g, hg, heq⟩
  · rw [hc x] at ha
    rw [hc y]
    exact (strictMono_gaussianProfile.monotone (by linarith : a - _ ≤ a)).trans ha
  · rw [heq x] at ha
    rw [heq y]
    have hag : a ≤ g x := strictMono_gaussianProfile.le_iff_le.mp ha
    have hxy := hg.dist_le_mul x y
    simp only [add_zero, NNReal.coe_inv, Real.coe_sqrt,
      Real.coe_toNNReal _ (show 0 ≤ (t : ℝ) - s from sub_nonneg.mpr hst.le), Real.dist_eq] at hxy
    apply strictMono_gaussianProfile.monotone
    rw [div_eq_mul_inv]
    nlinarith [le_abs_self (g x - g y)]
/-- An event with probability at least one half at one point has a Gaussian lower bound
at every other terminal point. -/
theorem gaussianProfile_neg_dist_le_kernel_real (F : MetricFlow I)
    (s t : I) (hst : s < t) {A : Set (F.Slice s)} (hA : MeasurableSet A)
    (x y : F.Slice t) (hx : 1 / 2 ≤ (F.kernel s t hst.le x).real A) :
    gaussianProfile (-dist x y / Real.sqrt ((t : ℝ) - s)) ≤
      (F.kernel s t hst.le y).real A := by
  have h := F.gaussianProfile_sub_dist_le_integral s t hst
    (measurable_const.indicator hA)
    (u := A.indicator 1)
    (fun z => by by_cases hz : z ∈ A <;> simp [hz]) x y (a := 0)
    (by simpa [integral_indicator_one hA, gaussianProfile_zero] using hx)
  simpa only [integral_indicator_one hA, zero_sub, neg_div] using h
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The Gaussian event comparison as an extended nonnegative measure inequality. -/
theorem gaussianProfile_neg_dist_le_kernel (F : MetricFlow I)
    (s t : I) (hst : s < t) {A : Set (F.Slice s)} (hA : MeasurableSet A)
    (x y : F.Slice t) (hx : (1 / 2 : ℝ≥0∞) ≤ F.kernel s t hst.le x A) :
    ENNReal.ofReal (gaussianProfile (-dist x y / Real.sqrt ((t : ℝ) - s))) ≤
      F.kernel s t hst.le y A := by
  have hxr : 1 / 2 ≤ (F.kernel s t hst.le x).real A := by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    simpa using hx
  have h := ENNReal.ofReal_le_ofReal
    (F.gaussianProfile_neg_dist_le_kernel_real s t hst hA x y hxr)
  rwa [ofReal_measureReal (measure_ne_top _ _)] at h
/-- A diameter bound gives a uniform Gaussian lower bound for the event probability. -/
theorem gaussianProfile_neg_diameter_le_kernel (F : MetricFlow I)
    (s t : I) (hst : s < t) {A : Set (F.Slice s)} (hA : MeasurableSet A)
    (x y : F.Slice t) {D : ℝ} (hxy : dist x y ≤ D)
    (hx : (1 / 2 : ℝ≥0∞) ≤ F.kernel s t hst.le x A) :
    ENNReal.ofReal (gaussianProfile (-D / Real.sqrt ((t : ℝ) - s))) ≤
      F.kernel s t hst.le y A := by
  refine (ENNReal.ofReal_le_ofReal (strictMono_gaussianProfile.monotone ?_)).trans
    (F.gaussianProfile_neg_dist_le_kernel s t hst hA x y hx)
  exact div_le_div_of_nonneg_right (neg_le_neg hxy) (Real.sqrt_nonneg _)
end Bamler.MetricFlow

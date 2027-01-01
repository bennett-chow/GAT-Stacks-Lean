/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeGapInterpolationSpatial
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Ordinary weak time integration by parts from a proved FTC

Absolute continuity is derived from the integral representation; it is never an
input replacing the retained-time argument.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- The literal scalar weak time pairing, including boundary terms when the
time test does not vanish at the endpoints. -/
def weakHeatTimeIntervalPairing (U q φ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, U t * deriv φ t + q t * φ t

/-- A proved FTC representation supplies absolute continuity as a conclusion. -/
theorem weakHeatTime_absolutelyContinuous_of_FTC {U q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : IntervalIntegrable q volume a b)
    (hFTC : ∀ t ∈ Icc a b, (∫ s in a..t, q s) = U t - U a) :
    AbsolutelyContinuousOnInterval U a b := by
  have hp := hq.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => U a) a b :=
    (show ContDiffOn ℝ 1 (fun _ : ℝ => U a) (uIcc a b) from
      contDiffOn_const).absolutelyContinuousOnInterval
  apply (hc.fun_add hp).congr
  intro t ht
  have h := hFTC t (by simpa only [uIcc_of_le hab] using ht)
  dsimp
  linarith

/-- The same FTC identifies the ordinary derivative almost everywhere in the
integration interval; this is derived rather than a hypothesis on `U`. -/
theorem weakHeatTime_ae_deriv_of_FTC {U q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : IntervalIntegrable q volume a b)
    (hFTC : ∀ t ∈ Icc a b, (∫ s in a..t, q s) = U t - U a) :
    ∀ᵐ t, t ∈ uIoc a b → deriv U t = q t := by
  filter_upwards [hq.ae_hasDerivAt_integral, volume.ae_ne b] with t ht htb htI
  have htI' : t ∈ Ioc a b := by simpa only [uIoc_of_le hab] using htI
  have htopen : t ∈ Ioo a b := ⟨htI'.1, lt_of_le_of_ne htI'.2 htb⟩
  have heq : U =ᶠ[𝓝 t] (fun s => U a + ∫ u in a..s, q u) := by
    filter_upwards [isOpen_Ioo.mem_nhds htopen] with s hs
    have hh := hFTC s ⟨hs.1.le, hs.2.le⟩
    linarith
  rw [heq.deriv_eq]
  exact ((ht (uIoc_subset_uIcc htI) a (by simp)).const_add (U a)).deriv

/-- End-user weak-in-time integration by parts from an actual interval FTC.
Neither derivatives nor absolute continuity of `U` are assumed. -/
theorem weakHeatTime_integration_by_parts_of_FTC {U q φ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : IntervalIntegrable q volume a b)
    (hFTC : ∀ t ∈ Icc a b, (∫ s in a..t, q s) = U t - U a)
    (hφ : ContDiff ℝ 1 φ) :
    weakHeatTimeIntervalPairing U q φ a b = U b * φ b - U a * φ a := by
  have hU := weakHeatTime_absolutelyContinuous_of_FTC hab hq hFTC
  have hφac := hφ.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := b)
  have hd := weakHeatTime_ae_deriv_of_FTC hab hq hFTC
  have heq : (∫ t in a..b, deriv U t * φ t) = ∫ t in a..b, q t * φ t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with t ht htI
    rw [ht htI]
  have hi := hU.integral_mul_deriv_eq_deriv_mul hφac
  rw [heq] at hi
  unfold weakHeatTimeIntervalPairing
  rw [intervalIntegral.integral_add
    (hφac.intervalIntegrable_deriv.continuousOn_mul hU.continuousOn)
    (hq.mul_continuousOn hφ.continuous.continuousOn)]
  linarith

/-- A time test vanishing at the two endpoints annihilates the literal weak
defect once the interval FTC has been established. -/
theorem weakHeatTime_intervalPairing_eq_zero_of_FTC {U q φ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : IntervalIntegrable q volume a b)
    (hFTC : ∀ t ∈ Icc a b, (∫ s in a..t, q s) = U t - U a)
    (hφ : ContDiff ℝ 1 φ) (hφa : φ a = 0) (hφb : φ b = 0) :
    weakHeatTimeIntervalPairing U q φ a b = 0 := by
  rw [weakHeatTime_integration_by_parts_of_FTC hab hq hFTC hφ, hφa, hφb]
  ring

end RicciFlow.VolumeDichotomy

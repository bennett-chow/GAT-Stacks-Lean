/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.JointCurrent

/-! # The tested inequality for the three actual entries

This step combines the scalar strip theorem with the directional Levi
calculation and the spatial integration lemmas. No parameter derivative
of the original potential occurs in the result.
-/

open MeasureTheory Function Set
open scoped ContDiff

namespace Real

/-- A fixed background survives triangular probability averaging. -/
theorem tentValue_half_add {f : ℝ → ℝ} (hf : Continuous f) (b : ℝ) {d : ℝ} (hd : 0 < d) :
    tentValue (fun r => (b + f r) / 2) d = (b + tentValue f d) / 2 := by
  have hc : tentValue (fun _ => b) d = b := by
    have h := abs_tentValue_sub_le (u := fun _ => b) (a := b) (e := 0)
      hd continuousOn_const (fun _ _ => by simp)
    simpa [sub_eq_zero] using h
  rw [show (fun r => (b + f r) / 2) = (fun r => (1/2 : ℝ) * (b + f r))
      from funext fun _ => by ring, tentValue_const_mul,
    tentValue_add (f := fun _ => b) continuous_const hf, hc]
  ring

/-- Values outside the chosen parameter interval cannot affect the slope. -/
theorem tentSlope_congr {f g : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (eq : EqOn f g (Icc (-d) d)) : tentSlope f d = tentSlope g d := by
  unfold tentSlope
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hd.le]
  rintro x ⟨a, b⟩
  exact congrArg₂ (· - ·) (eq ⟨by linarith, b⟩) (eq ⟨by linarith, by linarith⟩)

end Real

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {U : Set E} {R d : ℝ} {J : E → E} {b : E → E → ℝ}
    {u : E → ℝ → ℝ} {φ : E → ℝ}

variable [FiniteDimensional ℝ E]

/-- The joint current gives the exact tested quadratic at every interior
width. The spatial density need not have integral one. -/
theorem HasPositiveJointCurrent.tent (h : HasPositiveJointCurrent μ U R J b u)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    (hp : ∀ x, 0 ≤ φ x) (v : E) (s : ℝ) (hd : 0 < d) (inside : d < R) :
    0 ≤ ((∫ x, φ x * b x v ∂μ) +
          ∫ x, Real.spatialWeight J φ v x * Real.tentValue (u x) d ∂μ) / 2 +
      s * (∫ x, fderiv ℝ φ x v * Real.tentSlope (u x) d ∂μ) +
      4 * s ^ 2 * ∫ x, φ x * Real.tentDiagonal (u x) d ∂μ := by
  obtain ⟨hr, sr⟩ := Real.spatialWeight_regular J hφ v
  have cr : HasCompactSupport (Real.spatialWeight J φ v) :=
    hc.of_isClosed_subset (isClosed_tsupport _) sr
  have hD : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have ha := continuous_spatial_pairing (μ := μ) hr cr h.1
  have hm := continuous_spatial_pairing (μ := μ) hD (hc.fderiv_apply ℝ v) h.1
  have hh := continuous_spatial_pairing (μ := μ) hφ.continuous hc h.1
  have test := (h.strip hφ hc hs hp v s).tent ((continuous_const.add ha).div_const _)
    hm hh hd inside
  rw [Real.tentValue_half_add ha _ hd, tentValue_integral hr cr h.1 hd,
    tentSlope_integral hD (hc.fderiv_apply ℝ v) h.1 hd,
    tentDiagonal_integral hφ.continuous hc h.1] at test
  exact test

omit [MeasurableSpace E] [BorelSpace E] in
/-- The average is continuous in the spatial variable at each fixed width. -/
theorem continuous_tentValue (hu : Continuous (uncurry u)) (hd : 0 < d) :
    Continuous (fun x => Real.tentValue (u x) d) := by
  unfold Real.tentValue
  simp_rw [intervalIntegral.integral_of_le hd.le, ← integral_Icc_eq_integral_Ioc]
  apply Continuous.div_const
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  exact (continuous_const.sub continuous_snd).mul
    (hu.add (hu.comp (continuous_fst.prodMk continuous_snd.neg)))

end MeasureTheory

namespace Real

/-- An oscillation estimate from the center suffices to bound all slopes.
The estimate need only hold on the interval actually being averaged. -/
theorem abs_tentSlope_le_of_center {f : ℝ → ℝ} {d L : ℝ} (hd : 0 < d)
    (hc : ContinuousOn f (Icc (-d) d))
    (osc : ∀ r ∈ Icc (-d) d, |f r - f 0| ≤ L * |r|) :
    |tentSlope f d| ≤ L := by
  have plus : Icc 0 d ⊆ Icc (-d) d := fun r hr => ⟨by linarith [hr.1], hr.2⟩
  have minus : MapsTo (fun r => -r) (Icc 0 d) (Icc (-d) d) := by
    rintro r ⟨b, c⟩
    exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  have hint : IntervalIntegrable (fun r => f r - f (-r)) volume 0 d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hd.le]
    exact (hc.mono plus).sub (hc.comp continuous_neg.continuousOn minus)
  have lin (b : ℝ) : IntervalIntegrable (fun r => (b * 2) * r) volume 0 d :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  have val (b : ℝ) : (∫ r in (0 : ℝ)..d, (b * 2) * r) = b * d ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have bound (r : ℝ) (hr : r ∈ Icc 0 d) :
      (-L * 2) * r ≤ f r - f (-r) ∧ f r - f (-r) ≤ L * 2 * r := by
    have p := osc r (plus hr)
    have m := osc (-r) (minus hr)
    rw [abs_neg, abs_of_nonneg hr.1] at m
    rw [abs_of_nonneg hr.1] at p
    constructor <;> linarith [abs_le.mp p, abs_le.mp m]
  have lo := intervalIntegral.integral_mono_on hd.le (lin (-L)) hint (fun r hr => (bound r hr).1)
  have hi := intervalIntegral.integral_mono_on hd.le hint (lin L) (fun r hr => (bound r hr).2)
  rw [val] at lo hi
  exact abs_le.mpr ⟨(le_div_iff₀ (by positivity : 0 < d ^ 2)).mpr lo,
    (div_le_iff₀ (by positivity : 0 < d ^ 2)).mpr hi⟩

end Real

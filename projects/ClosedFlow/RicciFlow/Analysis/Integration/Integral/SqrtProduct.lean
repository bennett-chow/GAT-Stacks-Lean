/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Integral Cauchy–Schwarz for nonnegative energy densities

Integrable nonnegative energies control mixed pairings through a pointwise
quadratic bound. The conclusions include integrability, before any integral
estimate is used. These scalar statements apply to actual metric gradient
pairings without choosing a measurable orthonormal frame.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace RicciFlow.Analysis.Integration.Integral
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The product of square roots of integrable nonnegative densities is integrable,
and its integral satisfies Cauchy–Schwarz. -/
theorem integrable_sqrt_mul_sqrt_and_integral_le
    {a b : X → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (ha0 : ∀ᵐ x ∂μ, 0 ≤ a x) (hb0 : ∀ᵐ x ∂μ, 0 ≤ b x) :
    Integrable (fun x => Real.sqrt (a x) * Real.sqrt (b x)) μ ∧
      (∫ x, Real.sqrt (a x) * Real.sqrt (b x) ∂μ) ≤
        Real.sqrt (∫ x, a x ∂μ) * Real.sqrt (∫ x, b x ∂μ) := by
  have hsa := Real.continuous_sqrt.comp_aestronglyMeasurable ha.aestronglyMeasurable
  have hsb := Real.continuous_sqrt.comp_aestronglyMeasurable hb.aestronglyMeasurable
  have hae : (fun x => Real.sqrt (a x) ^ 2) =ᵐ[μ] a := ha0.mono fun x hx => Real.sq_sqrt hx
  have hbe : (fun x => Real.sqrt (b x) ^ 2) =ᵐ[μ] b := hb0.mono fun x hx => Real.sq_sqrt hx
  have hLa : MemLp (fun x => Real.sqrt (a x)) 2 μ :=
    (memLp_two_iff_integrable_sq hsa).2 (ha.congr hae.symm)
  have hLb : MemLp (fun x => Real.sqrt (b x)) 2 μ :=
    (memLp_two_iff_integrable_sq hsb).2 (hb.congr hbe.symm)
  refine ⟨hLa.integrable_mul hLb, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => Real.sqrt_nonneg (a x))
    (Eventually.of_forall fun x => Real.sqrt_nonneg (b x))
    (by simpa using hLa) (by simpa using hLb)
  simp only [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h
  rw [integral_congr_ae hae, integral_congr_ae hbe] at h
  simpa only [Nat.cast_ofNat, ← Real.sqrt_eq_rpow] using h

/-- A measurable mixed density with square bounded by two integrable nonnegative
energies is integrable and has the expected integral Cauchy–Schwarz bound. -/
theorem integrable_and_abs_integral_le_of_sq_le_mul
    {a b c : X → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (ha0 : ∀ᵐ x ∂μ, 0 ≤ a x) (hb0 : ∀ᵐ x ∂μ, 0 ≤ b x)
    (hc : AEStronglyMeasurable c μ) (hbound : ∀ᵐ x ∂μ, c x ^ 2 ≤ a x * b x) :
    Integrable c μ ∧ |∫ x, c x ∂μ| ≤
      Real.sqrt (∫ x, a x ∂μ) * Real.sqrt (∫ x, b x ∂μ) := by
  obtain ⟨hi, hle⟩ := integrable_sqrt_mul_sqrt_and_integral_le ha hb ha0 hb0
  have hdom : ∀ᵐ x ∂μ, |c x| ≤ Real.sqrt (a x) * Real.sqrt (b x) := by
    filter_upwards [ha0, hbound] with x hx hy
    rw [← Real.sqrt_mul hx, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hy
  have hci : Integrable c μ := hi.mono' hc (by simpa only [Real.norm_eq_abs] using hdom)
  exact ⟨hci, abs_integral_le_integral_abs.trans ((integral_mono_ae hci.abs hi hdom).trans hle)⟩

end RicciFlow.Analysis.Integration.Integral

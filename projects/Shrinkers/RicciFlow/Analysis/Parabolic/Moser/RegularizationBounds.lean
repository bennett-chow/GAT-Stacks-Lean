/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Removing positive regularization and damping from actual local bounds -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis.Parabolic

/-- A uniform bound for every positive regularization removes the artificial
positive constant by a one-sided limit, then removes damping using only the
original upper time. No future time extension or strictly positive field is
required in the resulting bound. -/
theorem remove_regularized_exponential_bound
    {a b t ℓ u C J V : ℝ} (htb : t ≤ b) (hℓ : 0 ≤ ℓ) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (h : ∀ ε : ℝ, 0 < ε → Real.exp (-ℓ * (t - a)) * (ε + u) ≤ C * (J + ε * V)) :
    u ≤ Real.exp (ℓ * (b - a)) * C * J := by
  have hε (ε : ℝ) (hε : 0 < ε) :
      u ≤ Real.exp (ℓ * (t - a)) * C * (J + ε * V) := by
    have hh := mul_le_mul_of_nonneg_left (h ε hε) (Real.exp_pos (ℓ * (t - a))).le
    have he : Real.exp (ℓ * (t - a)) * Real.exp (-ℓ * (t - a)) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 1
      ring_nf
    rw [← mul_assoc, he, one_mul] at hh
    exact (by linarith : u ≤ ε + u).trans (by simpa only [mul_assoc] using hh)
  have hc : Continuous (fun ε : ℝ => Real.exp (ℓ * (t - a)) * C * (J + ε * V)) := by
    fun_prop
  have hlim := ge_of_tendsto (hc.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    (by filter_upwards [self_mem_nhdsWithin] with ε hpos; exact hε ε hpos)
  simp only [zero_mul, add_zero] at hlim
  exact hlim.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right htb a) hℓ)) hC) hJ)

/-- Exponential damping of a nonnegative regularized field can only decrease
its actual compact-set integral. The additive regularization has the exact
finite-volume cost, and damped integrability is proved. -/
theorem compact_damped_regularization_integral_le
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hK : IsCompact K) {u τ : X → ℝ}
    (hu : ContinuousOn u K) (hτ : ContinuousOn τ K) {a ℓ ε : ℝ}
    (hℓ : 0 ≤ ℓ) (hε : 0 ≤ ε) (hu0 : ∀ x ∈ K, 0 ≤ u x) (hτa : ∀ x ∈ K, a ≤ τ x) :
    IntegrableOn (fun x => Real.exp (-ℓ * (τ x - a)) * (ε + u x)) K μ ∧
    (∫ x in K, Real.exp (-ℓ * (τ x - a)) * (ε + u x) ∂μ) ≤
      (∫ x in K, u x ∂μ) + ε * μ.real K := by
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hi := hu.integrableOn_compact hK (μ := μ)
  have hireg : IntegrableOn (fun x => ε + u x) K μ := integrable_const ε |>.add hi
  have hcont : ContinuousOn (fun x => Real.exp (-ℓ * (τ x - a)) * (ε + u x)) K :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hτ.sub continuousOn_const))).mul (continuousOn_const.add hu)
  have hid := hcont.integrableOn_compact hK (μ := μ)
  refine ⟨hid, ?_⟩
  calc
    _ ≤ ∫ x in K, ε + u x ∂μ := setIntegral_mono_on hid hireg hK.measurableSet (by
      intro x hx
      exact mul_le_of_le_one_left (add_nonneg hε (hu0 x hx))
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hℓ)
          (sub_nonneg.mpr (hτa x hx)))))
    _ = _ := by
      rw [integral_add (integrable_const ε) hi, integral_const]
      simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
      ring

end RicciFlow.Analysis.Parabolic

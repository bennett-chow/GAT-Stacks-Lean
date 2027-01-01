/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Integral.ScalarWeakStrong

/-! Transfer of actual integral pairings under uniform changes in test functions.
A uniform global L1 bound is explicit, so the result also applies to measures
of infinite total mass without asserting that local convergence controls tails. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory

/-- A uniform L1 bound transfers convergent pairings to uniformly approximating
varying tests. Integrability is derived for the new pairings. The measures may
have infinite total mass; the actual tested functions retain a global L1 bound. -/
theorem tendsto_integral_mul_of_uniform_test_error
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) (f φ ψ : ∀ n, X n → ℝ)
    (hf : ∀ n, Integrable (f n) (μ n))
    (hbase : ∀ n, Integrable (fun x => f n x * φ n x) (μ n))
    (hdiff : ∀ n, AEStronglyMeasurable (fun x => ψ n x - φ n x) (μ n))
    {C : ℝ} (hbound : ∀ n, (∫ x, |f n x| ∂μ n) ≤ C)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (herr : ∀ n, ∀ᵐ x ∂μ n, |ψ n x - φ n x| ≤ ε n)
    {a : ℝ} (hknown : Tendsto (fun n => ∫ x, f n x * φ n x ∂μ n) atTop (𝓝 a)) :
    (∀ n, Integrable (fun x => f n x * ψ n x) (μ n)) ∧
      Tendsto (fun n => ∫ x, f n x * ψ n x ∂μ n) atTop (𝓝 a) := by
  have hdi (n : ℕ) : MemLp (fun x => ψ n x - φ n x) ∞ (μ n) :=
    memLp_top_of_bound (hdiff n) |ε n| ((herr n).mono (fun x hx => by
      simpa only [Real.norm_eq_abs] using hx.trans (le_abs_self _)))
  have hprod (n : ℕ) : Integrable (fun x => f n x * (ψ n x - φ n x)) (μ n) :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr (hf n)).mul (hdi n))
  have hi (n : ℕ) : Integrable (fun x => f n x * ψ n x) (μ n) := by
    apply ((hbase n).add (hprod n)).congr
    exact Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring
  have hb (n : ℕ) : |(∫ x, f n x * ψ n x ∂μ n) - ∫ x, f n x * φ n x ∂μ n| ≤
      |ε n| * C := by
    rw [← integral_sub (hi n) (hbase n)]
    simp_rw [← mul_sub]
    apply abs_integral_le_integral_abs.trans
    have hle := integral_mono_ae (hprod n).abs ((hf n).abs.const_mul |ε n|)
      ((herr n).mono fun x hx => by
        change |f n x * (ψ n x - φ n x)| ≤ |ε n| * |f n x|
        rw [abs_mul, mul_comm (|ε n|)]
        exact mul_le_mul_of_nonneg_left (hx.trans (le_abs_self _)) (abs_nonneg _))
    rw [integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (hbound n) (abs_nonneg _))
  have hd : Tendsto (fun n => (∫ x, f n x * ψ n x ∂μ n) - ∫ x, f n x * φ n x ∂μ n)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs] using hb n)
    simpa only [abs_zero, zero_mul] using hε.abs.mul_const C
  exact ⟨hi, by simpa only [sub_add_cancel, zero_add] using hd.add hknown⟩

end MeasureTheory

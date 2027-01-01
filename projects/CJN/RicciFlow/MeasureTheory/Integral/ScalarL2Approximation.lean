/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Integral.ScalarUniformApproximation
import Mathlib.MeasureTheory.Function.L2Space

/-! Scalar L2 approximation on varying measured spaces. Actual square integrals
and mixed pairings control strong error and products. For finite observations
whose pushforward measures converge weakly, the same measurable maps transfer
bounded continuous targets and test functions. These statements do not construct
singular gradients or identify the limiting Dirichlet energy. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory

/-- Real Cauchy--Schwarz, retaining actual integrability of both square terms. -/
theorem integral_abs_mul_le_sqrt_integral_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |f x * g x| ∂μ) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← abs_mul, ← Real.sqrt_eq_rpow] using hh

/-- The exact polarization identity for an actual scalar L2 error. -/
theorem integral_sq_sub_eq_of_memLp_two
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (f x - g x) ^ 2 ∂μ) =
      (∫ x, f x ^ 2 ∂μ) - 2 * (∫ x, f x * g x ∂μ) + ∫ x, g x ^ 2 ∂μ := by
  have hfg : Integrable (fun x => f x * g x) μ := by
    exact memLp_one_iff_integrable.mp (hf.mul hg)
  have h2fg : Integrable (fun x => 2 * (f x * g x)) μ := hfg.const_mul 2
  have hsub : Integrable (fun x => f x ^ 2 - 2 * (f x * g x)) μ :=
    hf.integrable_sq.sub h2fg
  have hfirst := integral_add hsub hg.integrable_sq
  have hsecond := integral_sub hf.integrable_sq h2fg
  simp_rw [sub_sq, mul_assoc]
  rw [hfirst, hsecond, integral_const_mul]

/-- On varying measured spaces, matching squared norms and mixed pairings force
strong L2 error convergence. The same scalar functions occur in all three limits. -/
theorem tendsto_integral_sq_sub_zero_of_pairing
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) (f g : ∀ n, X n → ℝ)
    (hf : ∀ n, MemLp (f n) 2 (μ n)) (hg : ∀ n, MemLp (g n) 2 (μ n)) {a : ℝ}
    (hff : Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ n) atTop (𝓝 a))
    (hfg : Tendsto (fun n => ∫ x, f n x * g n x ∂μ n) atTop (𝓝 a))
    (hgg : Tendsto (fun n => ∫ x, g n x ^ 2 ∂μ n) atTop (𝓝 a)) :
    Tendsto (fun n => ∫ x, (f n x - g n x) ^ 2 ∂μ n) atTop (𝓝 0) := by
  simp_rw [integral_sq_sub_eq_of_memLp_two (hf _) (hg _)]
  have hh := (hff.sub (hfg.const_mul 2)).add hgg
  simpa only [show a - 2 * a + a = 0 by ring] using hh

/-- Strong scalar L2 errors control the L1 error of products on varying measured
spaces. The two remaining L2 masses are actual convergent squared norms. -/
theorem tendsto_integral_abs_mul_sub_mul_of_sq_errors
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) (f g h k : ∀ n, X n → ℝ)
    (hf : ∀ n, MemLp (f n) 2 (μ n)) (hg : ∀ n, MemLp (g n) 2 (μ n))
    (hh : ∀ n, MemLp (h n) 2 (μ n)) (hk : ∀ n, MemLp (k n) 2 (μ n))
    (hfh : Tendsto (fun n => ∫ x, (f n x - h n x) ^ 2 ∂μ n) atTop (𝓝 0))
    (hgk : Tendsto (fun n => ∫ x, (g n x - k n x) ^ 2 ∂μ n) atTop (𝓝 0))
    {a b : ℝ}
    (hgg : Tendsto (fun n => ∫ x, g n x ^ 2 ∂μ n) atTop (𝓝 a))
    (hhh : Tendsto (fun n => ∫ x, h n x ^ 2 ∂μ n) atTop (𝓝 b)) :
    (∀ n, Integrable (fun x => |f n x * g n x - h n x * k n x|) (μ n)) ∧
      Tendsto (fun n => ∫ x, |f n x * g n x - h n x * k n x| ∂μ n) atTop (𝓝 0) := by
  have hi (n : ℕ) : Integrable (fun x => |f n x * g n x - h n x * k n x|) (μ n) :=
    ((memLp_one_iff_integrable.mp ((hf n).mul (hg n))).sub
      (memLp_one_iff_integrable.mp ((hh n).mul (hk n)))).abs
  have hbound (n : ℕ) : (∫ x, |f n x * g n x - h n x * k n x| ∂μ n) ≤
      Real.sqrt (∫ x, (f n x - h n x) ^ 2 ∂μ n) * Real.sqrt (∫ x, g n x ^ 2 ∂μ n) +
      Real.sqrt (∫ x, h n x ^ 2 ∂μ n) * Real.sqrt (∫ x, (g n x - k n x) ^ 2 ∂μ n) := by
    have hi₁ : Integrable (fun x => |(f n x - h n x) * g n x|) (μ n) :=
      (memLp_one_iff_integrable.mp (((hf n).sub (hh n)).mul (hg n))).abs
    have hi₂ : Integrable (fun x => |h n x * (g n x - k n x)|) (μ n) :=
      (memLp_one_iff_integrable.mp ((hh n).mul ((hg n).sub (hk n)))).abs
    calc
      _ ≤ ∫ x, |(f n x - h n x) * g n x| + |h n x * (g n x - k n x)| ∂μ n := by
        apply integral_mono (hi n) (hi₁.add hi₂)
        intro x
        change |f n x * g n x - h n x * k n x| ≤
          |(f n x - h n x) * g n x| + |h n x * (g n x - k n x)|
        have he : f n x * g n x - h n x * k n x =
            (f n x - h n x) * g n x + h n x * (g n x - k n x) := by ring
        rw [he]
        exact abs_add_le _ _
      _ = (∫ x, |(f n x - h n x) * g n x| ∂μ n) +
          ∫ x, |h n x * (g n x - k n x)| ∂μ n := integral_add hi₁ hi₂
      _ ≤ _ := add_le_add
        (integral_abs_mul_le_sqrt_integral_sq ((hf n).sub (hh n)) (hg n))
        (integral_abs_mul_le_sqrt_integral_sq (hh n) ((hg n).sub (hk n)))
  refine ⟨hi, squeeze_zero (fun n => integral_nonneg (fun x => abs_nonneg _)) hbound ?_⟩
  have hlim := ((Real.continuous_sqrt.tendsto 0).comp hfh).mul
    ((Real.continuous_sqrt.tendsto a).comp hgg)
  have hlim' := ((Real.continuous_sqrt.tendsto b).comp hhh).mul
    ((Real.continuous_sqrt.tendsto 0).comp hgk)
  simpa only [Real.sqrt_zero, zero_mul, mul_zero, add_zero, Function.comp_def] using hlim.add hlim'

namespace FiniteMeasure

/-- Weak pairing with the actual pullback of a bounded continuous limit and
convergence of squared norms imply strong L2 approximation through the same
maps. The pullback squared norm converges by weak measure convergence. -/
theorem tendsto_integral_sq_error_of_pairing_and_sqnorm
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) {μ : FiniteMeasure Y}
    (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    (u : Y →ᵇ ℝ) (v : ∀ n, X n → ℝ)
    (hv : ∀ n, MemLp (v n) 2 (σ n : Measure (X n)))
    (hnorm : Tendsto (fun n => ∫ x, (v n x) ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, (u y) ^ 2 ∂(μ : Measure Y))))
    (hpair : Tendsto (fun n => ∫ x, v n x * u (F n x) ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, (u y) ^ 2 ∂(μ : Measure Y)))) :
    (∀ n, Integrable (fun x => (v n x - u (F n x)) ^ 2) (σ n : Measure (X n))) ∧
      Tendsto (fun n => ∫ x, (v n x - u (F n x)) ^ 2 ∂(σ n : Measure (X n)))
        atTop (𝓝 0) := by
  have hu (n : ℕ) : MemLp (fun x => u (F n x)) 2 (σ n : Measure (X n)) :=
    MemLp.of_bound (u.continuous.measurable.comp (hF n)).aestronglyMeasurable ‖u‖
      (Eventually.of_forall fun x => u.norm_coe_le_norm _)
  have hgg : Tendsto (fun n => ∫ x, u (F n x) ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, (u y) ^ 2 ∂(μ : Measure Y))) := by
    have ht := tendsto_iff_forall_integral_tendsto.mp hμ (u * u)
    have hmap (n : ℕ) : (∫ y, (u * u) y ∂((σ n).map (F n) : Measure Y)) =
        ∫ x, u (F n x) ^ 2 ∂(σ n : Measure (X n)) := by
      change (∫ y, (u * u) y ∂Measure.map (F n) (σ n : Measure (X n))) = _
      rw [integral_map (hF n).aemeasurable
        (u * u).continuous.measurable.aestronglyMeasurable]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [BoundedContinuousFunction.mul_apply, pow_two]
    have heq : (∫ y, (u * u) y ∂(μ : Measure Y)) = ∫ y, (u y) ^ 2 ∂(μ : Measure Y) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        simp only [BoundedContinuousFunction.mul_apply, pow_two]
    simpa only [hmap, heq] using ht
  exact ⟨fun n => ((hv n).sub (hu n)).integrable_sq,
    tendsto_integral_sq_sub_zero_of_pairing (fun n => (σ n : Measure (X n)))
      v (fun n x => u (F n x)) hv hu hnorm hpair hgg⟩

/-- Strong L2 approximation through the measured-convergence maps gives
convergence against each fixed bounded continuous test function. -/
theorem tendsto_integral_mul_test_of_sq_error
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) {μ : FiniteMeasure Y}
    (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    (u ψ : Y →ᵇ ℝ) (v : ∀ n, X n → ℝ)
    (hv : ∀ n, MemLp (v n) 2 (σ n : Measure (X n)))
    (herr : Tendsto (fun n => ∫ x, (v n x - u (F n x)) ^ 2 ∂(σ n : Measure (X n)))
      atTop (𝓝 0)) :
    (∀ n, Integrable (fun x => v n x * ψ (F n x)) (σ n : Measure (X n))) ∧
      Tendsto (fun n => ∫ x, v n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, u y * ψ y ∂(μ : Measure Y))) := by
  have hp (w : Y →ᵇ ℝ) (n : ℕ) : MemLp (fun x => w (F n x)) 2 (σ n : Measure (X n)) :=
    MemLp.of_bound (w.continuous.measurable.comp (hF n)).aestronglyMeasurable ‖w‖
      (Eventually.of_forall fun x => w.norm_coe_le_norm _)
  have htest (w : Y →ᵇ ℝ) :
      Tendsto (fun n => ∫ x, w (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, w y ∂(μ : Measure Y))) := by
    have ht := tendsto_iff_forall_integral_tendsto.mp hμ w
    have hmap (n : ℕ) : (∫ y, w y ∂((σ n).map (F n) : Measure Y)) =
        ∫ x, w (F n x) ∂(σ n : Measure (X n)) :=
      integral_map (hF n).aemeasurable w.continuous.measurable.aestronglyMeasurable
    simpa only [hmap] using ht
  have hψ : Tendsto (fun n => ∫ x, ψ (F n x) ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, ψ y ^ 2 ∂(μ : Measure Y))) := by
    simpa only [BoundedContinuousFunction.mul_apply, pow_two] using htest (ψ * ψ)
  have hzero : Tendsto
      (fun n => ∫ x, |(v n x - u (F n x)) * ψ (F n x)| ∂(σ n : Measure (X n)))
      atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg (fun x => abs_nonneg _))
      (fun n => integral_abs_mul_le_sqrt_integral_sq ((hv n).sub (hp u n)) (hp ψ n))
    simpa only [Real.sqrt_zero, zero_mul, Function.comp_def, Pi.sub_apply] using
      ((Real.continuous_sqrt.tendsto 0).comp herr).mul
        ((Real.continuous_sqrt.tendsto _).comp hψ)
  have hi (n : ℕ) : Integrable (fun x => v n x * ψ (F n x)) (σ n : Measure (X n)) :=
    memLp_one_iff_integrable.mp ((hv n).mul (hp ψ n))
  have hu (n : ℕ) : Integrable (fun x => u (F n x) * ψ (F n x)) (σ n : Measure (X n)) :=
    memLp_one_iff_integrable.mp ((hp u n).mul (hp ψ n))
  have hd : Tendsto (fun n => (∫ x, v n x * ψ (F n x) ∂(σ n : Measure (X n))) -
      ∫ x, u (F n x) * ψ (F n x) ∂(σ n : Measure (X n))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) hzero
    rw [← integral_sub (hi n) (hu n)]
    simpa only [Real.norm_eq_abs, ← sub_mul] using
      norm_integral_le_integral_norm
        (f := fun x => v n x * ψ (F n x) - u (F n x) * ψ (F n x))
  refine ⟨hi, ?_⟩
  have hup := htest (u * ψ)
  simp only [BoundedContinuousFunction.mul_apply] at hup
  simpa only [sub_add_cancel, zero_add] using hd.add hup

end FiniteMeasure
end MeasureTheory

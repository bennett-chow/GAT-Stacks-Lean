/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Integral.ScalarWeakStrong
import RicciFlow.MeasureTheory.Integral.UniformTestTransport
import Mathlib.MeasureTheory.Function.LpOrder

/-! Strong scalar L2 convergence preserves absolute values and products on
varying finite measured observations. Bounded-continuous density admits
arbitrary L2 limit functions. The products have convergent actual L1 norms and
pairings against uniformly approximating varying tests, with integrability
retained. These theorems use one specified family of measurable approximation
maps and do not assert global convergence from merely local hypotheses. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory.FiniteMeasure

private theorem abs_integral_abs_mul_difference_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g ψ : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hψ : MemLp ψ 2 μ) :
    |(∫ x, |f x| * ψ x ∂μ) - ∫ x, |g x| * ψ x ∂μ| ≤
      Real.sqrt (∫ x, (f x - g x) ^ 2 ∂μ) * Real.sqrt (∫ x, ψ x ^ 2 ∂μ) := by
  have hfp : Integrable (fun x => |f x| * ψ x) μ :=
    memLp_one_iff_integrable.mp (hf.abs.mul hψ)
  have hgp : Integrable (fun x => |g x| * ψ x) μ :=
    memLp_one_iff_integrable.mp (hg.abs.mul hψ)
  have hsub : Integrable (fun x => (|f x| - |g x|) * ψ x) μ :=
    memLp_one_iff_integrable.mp ((hf.abs.sub hg.abs).mul hψ)
  have hbound : Integrable (fun x => (f x - g x) * ψ x) μ :=
    memLp_one_iff_integrable.mp ((hf.sub hg).mul hψ)
  rw [← integral_sub hfp hgp]
  simp_rw [← sub_mul]
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono hsub.abs hbound.abs (fun x => ?_)).trans
    (integral_abs_mul_le_sqrt_integral_sq (hf.sub hg) hψ)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le_abs_sub (f x) (g x)) (abs_nonneg _)

/-- Strong scalar L2 convergence on varying finite observations preserves weak
testing after absolute value. The target may be any L2 function. -/
theorem tendsto_integral_abs_mul_test_of_weak_and_norm
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [TopologicalSpace Y] [NormalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) {μ : FiniteMeasure Y} [(μ : Measure Y).WeaklyRegular]
    (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    (f : ∀ n, X n → ℝ) (u : Y → ℝ)
    (hf : ∀ n, MemLp (f n) 2 (σ n : Measure (X n)))
    (hu : MemLp u 2 (μ : Measure Y))
    (hweak : ∀ ψ : Y →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, u y * ψ y ∂(μ : Measure Y))))
    (hnorm : Tendsto (fun n => ∫ x, f n x ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y ^ 2 ∂(μ : Measure Y))))
    (ψ : Y →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, |f n x| * ψ (F n x) ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, |u y| * ψ y ∂(μ : Measure Y))) := by
  have hp (w : Y →ᵇ ℝ) (n : ℕ) : MemLp (fun x => w (F n x)) 2 (σ n : Measure (X n)) :=
    MemLp.of_bound (w.continuous.measurable.comp (hF n)).aestronglyMeasurable ‖w‖
      (Eventually.of_forall fun x => w.norm_coe_le_norm (F n x))
  have htest (w : Y →ᵇ ℝ) :
      Tendsto (fun n => ∫ x, w (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, w y ∂(μ : Measure Y))) := by
    have ht := tendsto_iff_forall_integral_tendsto.mp hμ w
    have hmap (n : ℕ) : (∫ y, w y ∂((σ n).map (F n) : Measure Y)) =
        ∫ x, w (F n x) ∂(σ n : Measure (X n)) :=
      integral_map (hF n).aemeasurable w.continuous.measurable.aestronglyMeasurable
    simpa only [hmap] using ht
  have hψ : MemLp ψ 2 (μ : Measure Y) :=
    MemLp.of_bound ψ.continuous.measurable.aestronglyMeasurable ‖ψ‖
      (Eventually.of_forall fun y => ψ.norm_coe_le_norm y)
  have hψsq : Tendsto (fun n => ∫ x, ψ (F n x) ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, ψ y ^ 2 ∂(μ : Measure Y))) := by
    simpa only [BoundedContinuousFunction.mul_apply, pow_two] using htest (ψ * ψ)
  let b := Real.sqrt (∫ y, ψ y ^ 2 ∂(μ : Measure Y))
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hsqrt : Tendsto
      (fun n => Real.sqrt (∫ x, ψ (F n x) ^ 2 ∂(σ n : Measure (X n)))) atTop (𝓝 b) :=
    (Real.continuous_sqrt.tendsto _).comp hψsq
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (3 * (2 * b + 1))
  have hden : 0 < 3 * (2 * b + 1) := by positivity
  have hη : 0 < η := div_pos hε hden
  have hbudget : η * (b + 1) + η * b = ε / 3 := by
    have heq : η * (3 * (2 * b + 1)) = ε := div_mul_cancel₀ ε (ne_of_gt hden)
    linarith
  have hu' : MemLp u (ENNReal.ofReal (2 : ℝ)) (μ : Measure Y) := by simpa using hu
  obtain ⟨φ, hφ, hφlp⟩ := hu'.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < η ^ 2 / 2)
  have hφbound : (∫ y, (u y - φ y) ^ 2 ∂(μ : Measure Y)) ≤ η ^ 2 / 2 := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hφ
  have hφlp' : MemLp φ 2 (μ : Measure Y) := by simpa using hφlp
  have herror := tendsto_integral_sq_sub_pullback_of_weak_and_norm
    σ F hF hμ u f hu hf hnorm φ (hweak φ)
  have hsmall : (∫ y, (u y - φ y) ^ 2 ∂(μ : Measure Y)) < η ^ 2 :=
    hφbound.trans_lt (by nlinarith [sq_pos_of_pos hη])
  have hevent := herror.eventually (gt_mem_nhds hsmall)
  have htest' : Tendsto (fun n => ∫ x, |φ (F n x)| * ψ (F n x) ∂(σ n : Measure (X n)))
      atTop (𝓝 (∫ y, |φ y| * ψ y ∂(μ : Measure Y))) := by
    simpa only [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.coe_abs,
      Pi.abs_apply] using htest (|φ| * ψ)
  filter_upwards [hevent, hsqrt.eventually (gt_mem_nhds (by linarith : b < b + 1)),
    Metric.tendsto_nhds.mp htest' (ε / 3) (by positivity)] with n hn hpn htn
  have hsource : |(∫ x, |f n x| * ψ (F n x) ∂(σ n : Measure (X n))) -
      ∫ x, |φ (F n x)| * ψ (F n x) ∂(σ n : Measure (X n))| ≤ η * (b + 1) := by
    exact (abs_integral_abs_mul_difference_le (hf n) (hp φ n) (hp ψ n)).trans
      (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hη.le, hn.le⟩) hpn.le
        (Real.sqrt_nonneg _) hη.le)
  have htarget : |(∫ y, |u y| * ψ y ∂(μ : Measure Y)) -
      ∫ y, |φ y| * ψ y ∂(μ : Measure Y)| ≤ η * b := by
    exact (abs_integral_abs_mul_difference_le hu hφlp' hψ).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hη.le, hsmall.le⟩) hb)
  rw [Real.dist_eq] at htn ⊢
  have htri := abs_sub_le (∫ x, |f n x| * ψ (F n x) ∂(σ n : Measure (X n)))
    (∫ x, |φ (F n x)| * ψ (F n x) ∂(σ n : Measure (X n)))
    (∫ y, |u y| * ψ y ∂(μ : Measure Y))
  have htri' := abs_sub_le (∫ x, |φ (F n x)| * ψ (F n x) ∂(σ n : Measure (X n)))
    (∫ y, |φ y| * ψ y ∂(μ : Measure Y)) (∫ y, |u y| * ψ y ∂(μ : Measure Y))
  rw [abs_sub_comm (∫ y, |φ y| * ψ y ∂(μ : Measure Y))] at htri'
  linarith only [hsource, htarget, htn, htri, htri', hbudget, hε]

/-- Products of strongly L2-converging scalar families have convergent actual
L1 norms on the same varying finite observations. No boundedness of either
limit function is assumed. -/
theorem tendsto_integral_abs_mul_of_weak_and_norm
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [TopologicalSpace Y] [NormalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) {μ : FiniteMeasure Y} [(μ : Measure Y).WeaklyRegular]
    (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    (f g : ∀ n, X n → ℝ) (u v : Y → ℝ)
    (hf : ∀ n, MemLp (f n) 2 (σ n : Measure (X n)))
    (hg : ∀ n, MemLp (g n) 2 (σ n : Measure (X n)))
    (hu : MemLp u 2 (μ : Measure Y)) (hv : MemLp v 2 (μ : Measure Y))
    (hweakf : ∀ ψ : Y →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, u y * ψ y ∂(μ : Measure Y))))
    (hweakg : ∀ ψ : Y →ᵇ ℝ,
      Tendsto (fun n => ∫ x, g n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, v y * ψ y ∂(μ : Measure Y))))
    (hnormf : Tendsto (fun n => ∫ x, f n x ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y ^ 2 ∂(μ : Measure Y))))
    (hnormg : Tendsto (fun n => ∫ x, g n x ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, v y ^ 2 ∂(μ : Measure Y)))) :
    Tendsto (fun n => ∫ x, |f n x * g n x| ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, |u y * v y| ∂(μ : Measure Y))) := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hnormf).bddAbove
  have hbound (n : ℕ) : (∫ x, |f n x| ^ 2 ∂(σ n : Measure (X n))) ≤ C := by
    simpa only [sq_abs] using hC (mem_range_self n)
  have hnormg' : Tendsto (fun n => ∫ x, |g n x| ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, |v y| ^ 2 ∂(μ : Measure Y))) := by
    simpa only [sq_abs] using hnormg
  have ht := (tendsto_integral_mul_of_weak_and_strong σ F hF hμ
    (fun n x => |f n x|) (fun n x => |g n x|) (fun y => |u y|) (fun y => |v y|)
    (fun n => (hf n).abs) (fun n => (hg n).abs) hu.abs hv.abs hbound
    (tendsto_integral_abs_mul_test_of_weak_and_norm σ F hF hμ f u hf hu hweakf hnormf)
    (tendsto_integral_abs_mul_test_of_weak_and_norm σ F hF hμ g v hg hv hweakg hnormg)
    hnormg').2
  simpa only [abs_mul] using ht

/-- Products of strong L2 families retain every fixed bounded continuous test
pairing. Together with L1-norm convergence this is strong scalar L1 convergence
on the specified finite observations. -/
theorem tendsto_integral_mul_mul_test_of_weak_and_norm
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [TopologicalSpace Y] [NormalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) {μ : FiniteMeasure Y} [(μ : Measure Y).WeaklyRegular]
    (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    (f g : ∀ n, X n → ℝ) (u v : Y → ℝ)
    (hf : ∀ n, MemLp (f n) 2 (σ n : Measure (X n)))
    (hg : ∀ n, MemLp (g n) 2 (σ n : Measure (X n)))
    (hu : MemLp u 2 (μ : Measure Y)) (hv : MemLp v 2 (μ : Measure Y))
    (hweakf : ∀ ψ : Y →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, u y * ψ y ∂(μ : Measure Y))))
    (hweakg : ∀ ψ : Y →ᵇ ℝ,
      Tendsto (fun n => ∫ x, g n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, v y * ψ y ∂(μ : Measure Y))))
    (hnormf : Tendsto (fun n => ∫ x, f n x ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y ^ 2 ∂(μ : Measure Y))))
    (hnormg : Tendsto (fun n => ∫ x, g n x ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, v y ^ 2 ∂(μ : Measure Y))))
    (ψ : Y →ᵇ ℝ) :
    (∀ n, Integrable (fun x => f n x * g n x * ψ (F n x)) (σ n : Measure (X n))) ∧
    Tendsto (fun n => ∫ x, f n x * g n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y * v y * ψ y ∂(μ : Measure Y))) := by
  have hp (n : ℕ) : MemLp (fun x => ψ (F n x)) ∞ (σ n : Measure (X n)) :=
    MemLp.of_bound (ψ.continuous.measurable.comp (hF n)).aestronglyMeasurable ‖ψ‖
      (Eventually.of_forall fun x => ψ.norm_coe_le_norm (F n x))
  have hψ : MemLp ψ ∞ (μ : Measure Y) :=
    MemLp.of_bound ψ.continuous.measurable.aestronglyMeasurable ‖ψ‖
      (Eventually.of_forall fun y => ψ.norm_coe_le_norm y)
  have hfp (n : ℕ) : MemLp (fun x => f n x * ψ (F n x)) 2 (σ n : Measure (X n)) :=
    (hf n).mul (hp n)
  have hup : MemLp (fun y => u y * ψ y) 2 (μ : Measure Y) := hu.mul hψ
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hnormf).bddAbove
  have hbound (n : ℕ) : (∫ x, (f n x * ψ (F n x)) ^ 2 ∂(σ n : Measure (X n))) ≤
      ‖ψ‖ ^ 2 * C := by
    have hle : (∫ x, (f n x * ψ (F n x)) ^ 2 ∂(σ n : Measure (X n))) ≤
        ∫ x, ‖ψ‖ ^ 2 * f n x ^ 2 ∂(σ n : Measure (X n)) := by
      apply integral_mono (hfp n).integrable_sq ((hf n).integrable_sq.const_mul _)
      intro x
      change (f n x * ψ (F n x)) ^ 2 ≤ ‖ψ‖ ^ 2 * f n x ^ 2
      rw [mul_pow, mul_comm (‖ψ‖ ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hh := (sq_le_sq₀ (abs_nonneg (ψ (F n x))) (norm_nonneg ψ)).mpr
        (ψ.norm_coe_le_norm (F n x))
      simpa only [sq_abs] using hh
    rw [integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (hC (mem_range_self n)) (sq_nonneg _))
  have hweakfp (φ : Y →ᵇ ℝ) :
      Tendsto (fun n => ∫ x, (f n x * ψ (F n x)) * φ (F n x) ∂(σ n : Measure (X n)))
        atTop (𝓝 (∫ y, (u y * ψ y) * φ y ∂(μ : Measure Y))) := by
    simpa only [BoundedContinuousFunction.mul_apply, mul_assoc] using hweakf (ψ * φ)
  have ht := tendsto_integral_mul_of_weak_and_strong σ F hF hμ
    (fun n x => f n x * ψ (F n x)) g (fun y => u y * ψ y) v hfp hg hup hv
    hbound hweakfp hweakg hnormg
  simpa only [mul_right_comm] using ht

/-- The product pairings also converge for uniformly approximating varying
tests. The actual L1 bound is derived from the proved product-norm convergence. -/
theorem tendsto_integral_mul_mul_varying_test_of_weak_and_norm
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [TopologicalSpace Y] [NormalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) {μ : FiniteMeasure Y} [(μ : Measure Y).WeaklyRegular]
    (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    (f g : ∀ n, X n → ℝ) (u v : Y → ℝ)
    (hf : ∀ n, MemLp (f n) 2 (σ n : Measure (X n)))
    (hg : ∀ n, MemLp (g n) 2 (σ n : Measure (X n)))
    (hu : MemLp u 2 (μ : Measure Y)) (hv : MemLp v 2 (μ : Measure Y))
    (hweakf : ∀ ψ : Y →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, u y * ψ y ∂(μ : Measure Y))))
    (hweakg : ∀ ψ : Y →ᵇ ℝ,
      Tendsto (fun n => ∫ x, g n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, v y * ψ y ∂(μ : Measure Y))))
    (hnormf : Tendsto (fun n => ∫ x, f n x ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y ^ 2 ∂(μ : Measure Y))))
    (hnormg : Tendsto (fun n => ∫ x, g n x ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, v y ^ 2 ∂(μ : Measure Y))))
    (ψ : Y →ᵇ ℝ) (ψn : ∀ n, X n → ℝ)
    (hψn : ∀ n, AEStronglyMeasurable (ψn n) (σ n : Measure (X n)))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (herr : ∀ n, ∀ᵐ x ∂(σ n : Measure (X n)), |ψn n x - ψ (F n x)| ≤ ε n) :
    (∀ n, Integrable (fun x => f n x * g n x * ψn n x) (σ n : Measure (X n))) ∧
    Tendsto (fun n => ∫ x, f n x * g n x * ψn n x ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y * v y * ψ y ∂(μ : Measure Y))) := by
  have hnorm := tendsto_integral_abs_mul_of_weak_and_norm σ F hF hμ f g u v
    hf hg hu hv hweakf hweakg hnormf hnormg
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hnorm).bddAbove
  obtain ⟨hi, ht⟩ := tendsto_integral_mul_mul_test_of_weak_and_norm σ F hF hμ f g u v
    hf hg hu hv hweakf hweakg hnormf hnormg ψ
  exact tendsto_integral_mul_of_uniform_test_error (fun n => (σ n : Measure (X n)))
    (fun n x => f n x * g n x) (fun n x => ψ (F n x)) ψn
    (fun n => memLp_one_iff_integrable.mp ((hf n).mul (hg n))) hi
    (fun n => (hψn n).sub (ψ.continuous.measurable.comp (hF n)).aestronglyMeasurable)
    (fun n => hC (mem_range_self n)) hε herr ht

end MeasureTheory.FiniteMeasure

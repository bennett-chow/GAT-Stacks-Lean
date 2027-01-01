/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Integral.ScalarL2Approximation
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Scalar weak–strong pairing on varying finite observations. Weak convergence
of the actual pushed measures, scalar test pairings and square norms determine
errors against bounded continuous approximants. Their density in the actual
limit L2 space gives pairing convergence for arbitrary square-integrable limit
functions. Uniformly approximating varying tests are also admitted. This is a
scalar convergence layer; it neither constructs limit gradients nor identifies
Dirichlet energies, and does not assert global convergence on infinite volume. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory.FiniteMeasure

private theorem memLp_pullback_bounded
    {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : FiniteMeasure X) {F : X → Y} (hF : Measurable F) (u : Y →ᵇ ℝ) :
    MemLp (fun x => u (F x)) 2 (σ : Measure X) :=
  MemLp.of_bound (u.continuous.measurable.comp hF).aestronglyMeasurable ‖u‖
    (Eventually.of_forall fun x => u.norm_coe_le_norm (F x))

private theorem tendsto_integral_pullback_bounded
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) {μ : FiniteMeasure Y}
    (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ)) (u : Y →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, u (F n x) ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y ∂(μ : Measure Y))) := by
  have ht := tendsto_iff_forall_integral_tendsto.mp hμ u
  have hmap (n : ℕ) : (∫ y, u y ∂((σ n).map (F n) : Measure Y)) =
      ∫ x, u (F n x) ∂(σ n : Measure (X n)) :=
    integral_map (hF n).aemeasurable u.continuous.measurable.aestronglyMeasurable
  simpa only [hmap] using ht

/-- Weak pairings and norm convergence determine the exact error relative to
every bounded continuous approximant, even for an arbitrary L2 target. -/
theorem tendsto_integral_sq_sub_pullback_of_weak_and_norm
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) {μ : FiniteMeasure Y}
    (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    (u : Y → ℝ) (v : ∀ n, X n → ℝ)
    (hu : MemLp u 2 (μ : Measure Y))
    (hv : ∀ n, MemLp (v n) 2 (σ n : Measure (X n)))
    (hnorm : Tendsto (fun n => ∫ x, v n x ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y ^ 2 ∂(μ : Measure Y))))
    (ψ : Y →ᵇ ℝ)
    (hpair : Tendsto (fun n => ∫ x, v n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y * ψ y ∂(μ : Measure Y)))) :
    Tendsto (fun n => ∫ x, (v n x - ψ (F n x)) ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, (u y - ψ y) ^ 2 ∂(μ : Measure Y))) := by
  have hp := fun n => memLp_pullback_bounded (σ n) (hF n) ψ
  have hψ : MemLp ψ 2 (μ : Measure Y) :=
    MemLp.of_bound ψ.continuous.measurable.aestronglyMeasurable ‖ψ‖
      (Eventually.of_forall fun y => ψ.norm_coe_le_norm _)
  simp_rw [integral_sq_sub_eq_of_memLp_two (hv _) (hp _)]
  rw [integral_sq_sub_eq_of_memLp_two hu hψ]
  have hsq : Tendsto (fun n => ∫ x, ψ (F n x) ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, ψ y ^ 2 ∂(μ : Measure Y))) := by
    simpa only [BoundedContinuousFunction.mul_apply, pow_two] using
      tendsto_integral_pullback_bounded σ F hF hμ (ψ * ψ)
  exact (hnorm.sub (hpair.const_mul 2)).add hsq

private theorem abs_integral_mul_difference_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g h : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    |(∫ x, f x * g x ∂μ) - ∫ x, f x * h x ∂μ| ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, (g x - h x) ^ 2 ∂μ) := by
  have hfg : Integrable (fun x => f x * g x) μ := memLp_one_iff_integrable.mp (hf.mul hg)
  have hfh : Integrable (fun x => f x * h x) μ := memLp_one_iff_integrable.mp (hf.mul hh)
  rw [← integral_sub hfg hfh]
  simp_rw [← mul_sub]
  exact abs_integral_le_integral_abs.trans
    (integral_abs_mul_le_sqrt_integral_sq hf (hg.sub hh))

/-- A weakly converging L2-bounded family pairs continuously with a strongly
converging family on varying finite measured spaces. Both limit functions may
be arbitrary L2 functions. Density is applied on the actual limit measure. -/
theorem tendsto_integral_mul_of_weak_and_strong
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [TopologicalSpace Y] [NormalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) {μ : FiniteMeasure Y} [(μ : Measure Y).WeaklyRegular]
    (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    (f g : ∀ n, X n → ℝ) (u v : Y → ℝ)
    (hf : ∀ n, MemLp (f n) 2 (σ n : Measure (X n)))
    (hg : ∀ n, MemLp (g n) 2 (σ n : Measure (X n)))
    (hu : MemLp u 2 (μ : Measure Y)) (hv : MemLp v 2 (μ : Measure Y))
    {C : ℝ} (hbound : ∀ n, (∫ x, f n x ^ 2 ∂(σ n : Measure (X n))) ≤ C)
    (hweakf : ∀ ψ : Y →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, u y * ψ y ∂(μ : Measure Y))))
    (hweakg : ∀ ψ : Y →ᵇ ℝ,
      Tendsto (fun n => ∫ x, g n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, v y * ψ y ∂(μ : Measure Y))))
    (hnormg : Tendsto (fun n => ∫ x, g n x ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, v y ^ 2 ∂(μ : Measure Y)))) :
    (∀ n, Integrable (fun x => f n x * g n x) (σ n : Measure (X n))) ∧
      Tendsto (fun n => ∫ x, f n x * g n x ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, u y * v y ∂(μ : Measure Y))) := by
  refine ⟨fun n => memLp_one_iff_integrable.mp ((hf n).mul (hg n)), ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let a := Real.sqrt C
  let b := Real.sqrt (∫ y, u y ^ 2 ∂(μ : Measure Y))
  let η := ε / (3 * (a + b + 1))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hden : 0 < 3 * (a + b + 1) := by positivity
  have hη : 0 < η := div_pos hε hden
  have hbudget : (a + b) * η < ε / 3 := by
    have heq : η * (3 * (a + b + 1)) = ε := div_mul_cancel₀ ε (ne_of_gt hden)
    nlinarith
  have hv' : MemLp v (ENNReal.ofReal (2 : ℝ)) (μ : Measure Y) := by
    simpa using hv
  obtain ⟨ψ, hψ, hψlp⟩ := hv'.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < η ^ 2 / 2)
  have hψbound : (∫ y, (v y - ψ y) ^ 2 ∂(μ : Measure Y)) ≤ η ^ 2 / 2 := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hψ
  have hψlp' : MemLp ψ 2 (μ : Measure Y) := by simpa using hψlp
  have herror := tendsto_integral_sq_sub_pullback_of_weak_and_norm
    σ F hF hμ v g hv hg hnormg ψ (hweakg ψ)
  have hsmall : (∫ y, (v y - ψ y) ^ 2 ∂(μ : Measure Y)) < η ^ 2 :=
    hψbound.trans_lt (by nlinarith [sq_pos_of_pos hη])
  have hevent := herror.eventually (gt_mem_nhds hsmall)
  have htest := Metric.tendsto_nhds.mp (hweakf ψ) (ε / 3) (by positivity)
  filter_upwards [hevent, htest] with n hn htn
  have hp := memLp_pullback_bounded (σ n) (hF n) ψ
  have hsource : |(∫ x, f n x * g n x ∂(σ n : Measure (X n))) -
      ∫ x, f n x * ψ (F n x) ∂(σ n : Measure (X n))| ≤ a * η := by
    exact (abs_integral_mul_difference_le (hf n) (hg n) hp).trans
      (mul_le_mul (Real.sqrt_le_sqrt (hbound n))
        (Real.sqrt_le_iff.mpr ⟨hη.le, hn.le⟩) (Real.sqrt_nonneg _) ha)
  have htarget : |(∫ y, u y * v y ∂(μ : Measure Y)) -
      ∫ y, u y * ψ y ∂(μ : Measure Y)| ≤ b * η := by
    exact (abs_integral_mul_difference_le hu hv hψlp').trans
      (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_iff.mpr ⟨hη.le, hsmall.le⟩) hb)
  rw [Real.dist_eq] at htn ⊢
  have htri := abs_sub_le (∫ x, f n x * g n x ∂(σ n : Measure (X n)))
    (∫ x, f n x * ψ (F n x) ∂(σ n : Measure (X n)))
    (∫ y, u y * v y ∂(μ : Measure Y))
  have htri' := abs_sub_le (∫ x, f n x * ψ (F n x) ∂(σ n : Measure (X n)))
    (∫ y, u y * ψ y ∂(μ : Measure Y)) (∫ y, u y * v y ∂(μ : Measure Y))
  rw [abs_sub_comm (∫ y, u y * ψ y ∂(μ : Measure Y))] at htri'
  nlinarith only [hsource, htarget, htn, htri, htri', hbudget, hε]

/-- Uniformly approximating tests may vary on the source spaces. Weak scalar
testing extends to them from fixed bounded continuous tests, using the actual
finite observation masses and an L2 bound on the tested family. -/
theorem tendsto_integral_mul_varying_test_of_weak
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) {μ : FiniteMeasure Y}
    (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    (f : ∀ n, X n → ℝ) (u : Y → ℝ)
    (hf : ∀ n, MemLp (f n) 2 (σ n : Measure (X n)))
    (hu : MemLp u 2 (μ : Measure Y))
    {C : ℝ} (hbound : ∀ n, (∫ x, f n x ^ 2 ∂(σ n : Measure (X n))) ≤ C)
    (ψ : Y →ᵇ ℝ) (ψn : ∀ n, X n → ℝ)
    (hψn : ∀ n, AEStronglyMeasurable (ψn n) (σ n : Measure (X n)))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (herr : ∀ n, ∀ᵐ x ∂(σ n : Measure (X n)), |ψn n x - ψ (F n x)| ≤ ε n)
    (hweak : Tendsto (fun n => ∫ x, f n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y * ψ y ∂(μ : Measure Y)))) :
    Integrable (fun y => u y * ψ y) (μ : Measure Y) ∧
    (∀ n, Integrable (fun x => f n x * ψn n x) (σ n : Measure (X n))) ∧
      Tendsto (fun n => ∫ x, f n x * ψn n x ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, u y * ψ y ∂(μ : Measure Y))) := by
  obtain ⟨hi, _⟩ := tendsto_integral_square_of_tendsto_map_of_uniform_error
    σ F hF hμ ψ ψn hψn hε herr
  have hp (n : ℕ) : MemLp (ψn n) 2 (σ n : Measure (X n)) :=
    (memLp_two_iff_integrable_sq (hψn n)).mpr (hi n)
  have he := (tendsto_integral_sq_error_of_tendsto_map_of_uniform_error
    σ F hF hμ ψ ψn hψn hε herr).2
  have hd : Tendsto (fun n => (∫ x, f n x * ψn n x ∂(σ n : Measure (X n))) -
      ∫ x, f n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_)
      (by simpa only [Real.sqrt_zero, mul_zero, Function.comp_def] using
        ((Real.continuous_sqrt.tendsto 0).comp he).const_mul (Real.sqrt C))
    rw [Real.norm_eq_abs]
    exact (abs_integral_mul_difference_le (hf n) (hp n)
      (memLp_pullback_bounded (σ n) (hF n) ψ)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hbound n)) (Real.sqrt_nonneg _))
  have hψ : MemLp ψ 2 (μ : Measure Y) :=
    MemLp.of_bound ψ.continuous.measurable.aestronglyMeasurable ‖ψ‖
      (Eventually.of_forall fun y => ψ.norm_coe_le_norm y)
  exact ⟨memLp_one_iff_integrable.mp (hu.mul hψ),
    fun n => memLp_one_iff_integrable.mp ((hf n).mul (hp n)),
    by simpa only [sub_add_cancel, zero_add] using hd.add hweak⟩

end MeasureTheory.FiniteMeasure

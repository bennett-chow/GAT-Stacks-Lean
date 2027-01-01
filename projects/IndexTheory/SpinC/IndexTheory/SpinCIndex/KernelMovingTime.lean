import IndexTheory.SpinCIndex.KernelTimeLipschitz
import IndexTheory.SpinCIndex.KernelAction

/-!
# Moving-time initial limits for original spectral kernel columns

An approximate delta column need not be bounded or convergent in L2. A uniform
L1 bound and its actual static weak limit against the positive-time kernel are
enough. The uniform kernel time estimate supplies the moving-time comparison.
Constructing the geometric Gaussian column and its static limit is separate.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace IndexTheory.SpinCIndex

variable {ι X : Type*} [MeasurableSpace X] {E : X → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [∀ x, CompleteSpace (E x)]

/-- The actual kernel integral is uniformly time-Lipschitz on an L1-bounded
family of input sections; all output values lie in the same original fiber. -/
theorem norm_integral_spectralSectionKernel_sub_le
    (μ : Measure X) (ψ : ι → ∀ x, E x) (rate : ι → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j x, ‖ψ j x‖ ≤ C * (rate j + 1) ^ m)
    {δ s t : ℝ} (hδ : 0 < δ) (hs : δ ≤ s) (ht : δ ≤ t)
    (hsum : Summable (fun j => Real.exp (-(δ / 2) * rate j)))
    (u : ∀ y, E y) (hu : Integrable (fun y => ‖u y‖) μ)
    (hi : ∀ j, Integrable (fun y => inner ℂ (ψ j y) (u y)) μ) (x : X) :
    ‖(∫ y, spectralSectionKernel ψ rate s x y (u y) ∂μ) -
        (∫ y, spectralSectionKernel ψ rate t x y (u y) ∂μ)‖ ≤
      ((∑' j, C ^ 2 * ((rate j + 1) ^ (m + m + 1) * Real.exp (-δ * rate j))) *
        ‖s - t‖) * ∫ y, ‖u y‖ ∂μ := by
  have his := (integrable_and_integral_spectralSectionKernel_apply μ ψ rate hrate C hC m hψ
    (hδ.trans_le hs) (Real.summable_exp_neg_mul_of_le_time rate hrate
      (by linarith : δ / 2 ≤ s / 2) hsum) u hu hi x).1
  have hit := (integrable_and_integral_spectralSectionKernel_apply μ ψ rate hrate C hC m hψ
    (hδ.trans_le ht) (Real.summable_exp_neg_mul_of_le_time rate hrate
      (by linarith : δ / 2 ≤ t / 2) hsum) u hu hi x).1
  rw [← integral_sub his hit]
  calc
    _ ≤ ∫ y, ‖spectralSectionKernel ψ rate s x y (u y) -
        spectralSectionKernel ψ rate t x y (u y)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ((∑' j, C ^ 2 * ((rate j + 1) ^ (m + m + 1) *
        Real.exp (-δ * rate j))) * ‖s - t‖) * ‖u y‖ ∂μ :=
      integral_mono (his.sub hit).norm (hu.const_mul _) (fun y =>
        norm_spectralSectionKernel_sub_apply_le ψ rate hrate C hC m hψ hδ hs ht hsum x y (u y))
    _ = _ := integral_const_mul _ _

/-- A static kernel weak limit and a uniformly L1-bounded approximate column
give the same limit at any times tending to the fixed positive time. -/
theorem tendsto_integral_spectralSectionKernel_moving_time
    (μ : Measure X) (ψ : ι → ∀ x, E x) (rate : ι → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j x, ‖ψ j x‖ ≤ C * (rate j + 1) ^ m)
    {A : Type*} {l : Filter A} (P : A → ∀ y, E y) (time : A → ℝ)
    {t : ℝ} (ht : 0 < t)
    (hsum : Summable (fun j => Real.exp (-(t / 4) * rate j)))
    (x : X) (v : E x) (htime : Tendsto time l (𝓝 t))
    (hweak : Tendsto (fun a => ∫ y, spectralSectionKernel ψ rate t x y (P a y) ∂μ)
      l (𝓝 v))
    (hint : ∀ᶠ a in l, Integrable (fun y => ‖P a y‖) μ ∧
      ∀ j, Integrable (fun y => inner ℂ (ψ j y) (P a y)) μ)
    (hL1 : ∃ B : ℝ, ∀ᶠ a in l, (∫ y, ‖P a y‖ ∂μ) ≤ B) :
    Tendsto (fun a => ∫ y, spectralSectionKernel ψ rate (time a) x y (P a y) ∂μ)
      l (𝓝 v) := by
  obtain ⟨B, hB⟩ := hL1
  let K : ℝ := ∑' j, C ^ 2 * ((rate j + 1) ^ (m + m + 1) * Real.exp (-(t / 2) * rate j))
  have hK : 0 ≤ K := tsum_nonneg (fun j => mul_nonneg (sq_nonneg _)
    (mul_nonneg (pow_nonneg (by linarith [hrate j]) _) (Real.exp_pos _).le))
  have hhalf : 0 < t / 2 := by positivity
  have hsum' : Summable (fun j => Real.exp (-((t / 2) / 2) * rate j)) := by
    simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hsum
  have hbound : Tendsto (fun a => (K * ‖time a - t‖) * B) l (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero, zero_mul] using
      ((htime.sub_const t).norm.const_mul K).mul_const B
  have hdiff : Tendsto (fun a =>
      (∫ y, spectralSectionKernel ψ rate (time a) x y (P a y) ∂μ) -
      (∫ y, spectralSectionKernel ψ rate t x y (P a y) ∂μ)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [htime.eventually (Ici_mem_nhds (show t / 2 < t by linarith)), hint, hB]
      with a ha hia hBa
    exact (norm_integral_spectralSectionKernel_sub_le μ ψ rate hrate C hC m hψ
      hhalf ha (by linarith : t / 2 ≤ t) hsum' (P a) hia.1 hia.2 x).trans
      (mul_le_mul_of_nonneg_left hBa (mul_nonneg hK (norm_nonneg _)))
  simpa only [sub_add_cancel, zero_add] using hdiff.add hweak

end IndexTheory.SpinCIndex

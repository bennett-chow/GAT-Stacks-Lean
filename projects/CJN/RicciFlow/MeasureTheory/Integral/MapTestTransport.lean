/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Integral.UniformTestTransport
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! Actual scalar test pairings are stable under uniformly close measurable maps.
Compactly supported continuous tests are covered without a Lipschitz hypothesis.
Global L1 control is explicit; local convergence alone does not control tails. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory

/-- Uniformly close measurable approximation maps give the same limiting
pairings against bounded uniformly continuous tests. A global L1 bound is
retained; no convergence at spatial infinity is inferred from local data. -/
theorem tendsto_integral_mul_test_sub_of_uniform_dist
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ∀ n, Measure (X n)) (f : ∀ n, X n → ℝ)
    (hf : ∀ n, Integrable (f n) (μ n)) {C : ℝ}
    (hbound : ∀ n, (∫ x, |f n x| ∂μ n) ≤ C)
    (F G : ∀ n, X n → Y) (hF : ∀ n, Measurable (F n))
    (hG : ∀ n, Measurable (G n))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ n, ∀ᵐ x ∂μ n, dist (F n x) (G n x) ≤ δ n)
    (ψ : Y →ᵇ ℝ) (hψ : UniformContinuous (ψ : Y → ℝ)) :
    (∀ n, Integrable (fun x => f n x * ψ (F n x)) (μ n)) ∧
    (∀ n, Integrable (fun x => f n x * ψ (G n x)) (μ n)) ∧
    Tendsto (fun n => (∫ x, f n x * ψ (G n x) ∂μ n) -
      ∫ x, f n x * ψ (F n x) ∂μ n) atTop (𝓝 0) := by
  have hi (P : ∀ n, X n → Y) (hP : ∀ n, Measurable (P n)) (n : ℕ) :
      Integrable (fun x => f n x * ψ (P n x)) (μ n) :=
    (hf n).mul_bdd (ψ.continuous.measurable.comp (hP n)).aestronglyMeasurable
      (Eventually.of_forall (fun x => ψ.norm_coe_le_norm (P n x)))
  refine ⟨hi F hF, hi G hG, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (|C| + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨d, hd, htest⟩ := Metric.uniformContinuous_iff.mp hψ η hη
  filter_upwards [hδ.eventually_lt_const hd] with n hn
  have he : ∀ᵐ x ∂μ n, |ψ (G n x) - ψ (F n x)| ≤ η :=
    (hclose n).mono (fun x hx => by
      have h := htest (hx.trans_lt hn)
      simpa only [Real.dist_eq, abs_sub_comm] using h.le)
  have hi' : Integrable (fun x => f n x * (ψ (G n x) - ψ (F n x))) (μ n) := by
    have hh : Integrable (fun x => f n x * ψ (G n x) - f n x * ψ (F n x)) (μ n) :=
      (hi G hG n).sub (hi F hF n)
    simpa only [← mul_sub] using hh
  have hb : |(∫ x, f n x * ψ (G n x) ∂μ n) -
      ∫ x, f n x * ψ (F n x) ∂μ n| ≤ η * C := by
    rw [← integral_sub (hi G hG n) (hi F hF n)]
    simp_rw [← mul_sub]
    apply abs_integral_le_integral_abs.trans
    have hh := integral_mono_ae hi'.abs ((hf n).abs.const_mul η)
      (he.mono fun x hx => by
        change |f n x * (ψ (G n x) - ψ (F n x))| ≤ η * |f n x|
        rw [abs_mul, mul_comm η]
        exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    rw [integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hbound n) hη.le)
  rw [Real.dist_eq, sub_zero]
  apply hb.trans_lt
  have hm : η * (|C| + 1) = ε := by
    dsimp [η]
    exact div_mul_cancel₀ _ (by positivity)
  have hc : C < |C| + 1 := by linarith [le_abs_self C]
  calc
    η * C < η * (|C| + 1) := mul_lt_mul_of_pos_left hc hη
    _ = ε := hm

end MeasureTheory

open scoped CompactlySupported
namespace MeasureTheory

/-- Compactly supported continuous tests are insensitive to a uniformly small
change of measurable approximation maps, under the actual uniform L1 bound. -/
theorem tendsto_integral_mul_compact_test_of_uniform_dist
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ∀ n, Measure (X n)) (f : ∀ n, X n → ℝ)
    (hf : ∀ n, Integrable (f n) (μ n)) {C : ℝ}
    (hbound : ∀ n, (∫ x, |f n x| ∂μ n) ≤ C)
    (F G : ∀ n, X n → Y) (hF : ∀ n, Measurable (F n))
    (hG : ∀ n, Measurable (G n))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ n, ∀ᵐ x ∂μ n, dist (F n x) (G n x) ≤ δ n)
    (ψ : C_c(Y, ℝ)) {a : ℝ}
    (hknown : Tendsto (fun n => ∫ x, f n x * ψ (F n x) ∂μ n) atTop (𝓝 a)) :
    (∀ n, Integrable (fun x => f n x * ψ (G n x)) (μ n)) ∧
      Tendsto (fun n => ∫ x, f n x * ψ (G n x) ∂μ n) atTop (𝓝 a) := by
  have h := tendsto_integral_mul_test_sub_of_uniform_dist μ f hf hbound F G hF hG
    hδ hclose ψ.toBoundedContinuousFunction
    (CompactlySupportedContinuousMapClass.uniformContinuous ψ)
  exact ⟨h.2.1, by simpa only [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
    sub_add_cancel, zero_add] using h.2.2.add hknown⟩

end MeasureTheory

/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Function.CompactLipschitzDense

/-! Compactly supported Lipschitz limit tests determine the bounded-continuous
weak scalar tests for uniformly L2-bounded families on finite observations.
All pairings use the same actual measurable approximation maps. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace MeasureTheory.FiniteMeasure

private theorem abs_integral_pairing_sub_le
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

/-- Compactly supported Lipschitz limit tests determine all bounded-continuous
weak scalar tests on finite varying observations. The same measurable maps and
actual L2 bound are retained, and density uses the actual regular limit measure. -/
theorem tendsto_integral_mul_test_of_compact_lipschitz_tests
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) {μ : FiniteMeasure Y} [(μ : Measure Y).Regular]
    (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    (f : ∀ n, X n → ℝ) (u : Y → ℝ)
    (hf : ∀ n, MemLp (f n) 2 (σ n : Measure (X n)))
    (hu : MemLp u 2 (μ : Measure Y)) {C : ℝ}
    (hbound : ∀ n, (∫ x, f n x ^ 2 ∂(σ n : Measure (X n))) ≤ C)
    (htest : ∀ χ : Y →ᵇ ℝ, HasCompactSupport (χ : Y → ℝ) →
      (∃ L, LipschitzWith L (χ : Y → ℝ)) →
      Tendsto (fun n => ∫ x, f n x * χ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, u y * χ y ∂(μ : Measure Y)))) (ψ : Y →ᵇ ℝ) :
    (∀ n, Integrable (fun x => f n x * ψ (F n x)) (σ n : Measure (X n))) ∧
      Tendsto (fun n => ∫ x, f n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, u y * ψ y ∂(μ : Measure Y))) := by
  have hp (w : Y →ᵇ ℝ) (n : ℕ) : MemLp (fun x => w (F n x)) 2 (σ n : Measure (X n)) :=
    MemLp.of_bound (w.continuous.measurable.comp (hF n)).aestronglyMeasurable ‖w‖
      (Eventually.of_forall fun x => w.norm_coe_le_norm _)
  have hq (w : Y →ᵇ ℝ) : MemLp (w : Y → ℝ) 2 (μ : Measure Y) :=
    MemLp.of_bound w.continuous.measurable.aestronglyMeasurable ‖w‖
      (Eventually.of_forall fun x => w.norm_coe_le_norm _)
  refine ⟨fun n => memLp_one_iff_integrable.mp ((hf n).mul (hp ψ n)), ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let D := Real.sqrt (∫ y, u y ^ 2 ∂(μ : Measure Y))
  let B := 2 * Real.sqrt C + D + 2
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hB : 0 < B := by dsimp [B]; positivity
  let η := ε / B
  have hη : 0 < η := div_pos hε hB
  have hηeq : B * η = ε := mul_div_cancel₀ _ hB.ne'
  obtain ⟨χ, L, hχL, hχc, _, hχe⟩ :=
    (hq ψ).exists_compact_lipschitz_integral_sq_sub_le (sq_pos_of_pos hη)
  have hweak (w : Y →ᵇ ℝ) : Tendsto
      (fun n => ∫ x, w (F n x) ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, w y ∂(μ : Measure Y))) := by
    have ht := tendsto_iff_forall_integral_tendsto.mp hμ w
    have hm (n : ℕ) : (∫ y, w y ∂((σ n).map (F n) : Measure Y)) =
        ∫ x, w (F n x) ∂(σ n : Measure (X n)) :=
      integral_map (hF n).aemeasurable w.continuous.measurable.aestronglyMeasurable
    simpa only [hm] using ht
  have he : Tendsto (fun n => ∫ x, (ψ (F n x) - χ (F n x)) ^ 2
      ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, (ψ y - χ y) ^ 2 ∂(μ : Measure Y))) := by
    simpa only [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.sub_apply,
      pow_two] using hweak ((ψ - χ) * (ψ - χ))
  have hroom : (∫ y, (ψ y - χ y) ^ 2 ∂(μ : Measure Y)) < (2 * η) ^ 2 := by
    nlinarith [sq_pos_of_pos hη]
  have hknown := Metric.tendsto_nhds.mp (htest χ hχc ⟨L, hχL⟩) η hη
  filter_upwards [he.eventually_lt_const hroom, hknown] with n hn hkn
  have hs : Real.sqrt (∫ x, (ψ (F n x) - χ (F n x)) ^ 2
      ∂(σ n : Measure (X n))) ≤ 2 * η :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hn.le⟩
  have ht : Real.sqrt (∫ y, (ψ y - χ y) ^ 2 ∂(μ : Measure Y)) ≤ η :=
    Real.sqrt_le_iff.mpr ⟨hη.le, hχe⟩
  have hleft := (abs_integral_pairing_sub_le (hf n) (hp ψ n) (hp χ n)).trans
    (mul_le_mul (Real.sqrt_le_sqrt (hbound n)) hs (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hright := (abs_integral_pairing_sub_le hu (hq ψ) (hq χ)).trans
    (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _))
  let a := ∫ x, f n x * ψ (F n x) ∂(σ n : Measure (X n))
  let b := ∫ x, f n x * χ (F n x) ∂(σ n : Measure (X n))
  let c := ∫ y, u y * χ y ∂(μ : Measure Y)
  let d := ∫ y, u y * ψ y ∂(μ : Measure Y)
  change |a - b| ≤ Real.sqrt C * (2 * η) at hleft
  change |d - c| ≤ D * η at hright
  change dist b c < η at hkn
  rw [Real.dist_eq] at hkn ⊢
  change |a - d| < ε
  have htri : |a - d| ≤ |a - b| + |b - c| + |d - c| := by
    have h₁ := abs_sub_le a b d
    have h₂ := abs_sub_le b c d
    rw [abs_sub_comm c d] at h₂
    linarith
  dsimp only [B] at hηeq
  nlinarith

end MeasureTheory.FiniteMeasure

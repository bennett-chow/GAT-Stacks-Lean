/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.ScalarGraphRecovery
import RicciFlow.MeasureTheory.Integral.ScalarWeakStrong

/-! Weak convergence of actual spatial-scalar graph laws controls scalar
pairings when the square norms are uniformly bounded. Clipping gives a uniform
L1 tail estimate. With scalar norm convergence, the existing weak/strong
scalar API identifies errors against every bounded continuous approximant.
All pairings use the original approximation maps. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates

private def scalarClip (N x : ℝ) : ℝ := min N (max (-N) x)

private theorem scalarClip_bounds {N : ℝ} (hN : 0 < N) (x : ℝ) :
    |scalarClip N x| ≤ N ∧ N * |x - scalarClip N x| ≤ x ^ 2 := by
  have hNN : -N ≤ N := by linarith
  constructor
  · exact abs_le.mpr ⟨le_min hNN (le_max_left _ _), min_le_left _ _⟩
  · by_cases hx : x ≤ -N
    · simp only [scalarClip, max_eq_left hx, min_eq_right hNN, sub_neg_eq_add]
      rw [abs_of_nonpos (by linarith : x + N ≤ 0)]
      nlinarith only [sq_nonneg (x + N / 2), sq_nonneg N]
    · by_cases hx' : N ≤ x
      · simp only [scalarClip, max_eq_right ((by linarith : -N ≤ x)), min_eq_left hx']
        rw [abs_of_nonneg (sub_nonneg.mpr hx')]
        nlinarith only [sq_nonneg (x - N / 2), sq_nonneg N]
      · simp only [scalarClip, max_eq_right (le_of_not_ge hx), min_eq_right (le_of_not_ge hx'),
          sub_self, abs_zero, mul_zero]
        exact sq_nonneg x

private theorem integral_scalarClip_error_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f q : X → ℝ} (hf : MemLp f 2 μ) (hq : Measurable q)
    {B N : ℝ} (hqb : ∀ x, |q x| ≤ B) (hN : 0 < N) :
    |(∫ x, f x * q x ∂μ) - ∫ x, scalarClip N (f x) * q x ∂μ| ≤
      (B / N) * ∫ x, f x ^ 2 ∂μ := by
  have hqm : MemLp q 2 μ := MemLp.of_bound hq.aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hqb x)
  have hccont : Continuous (scalarClip N) :=
    continuous_const.min (continuous_const.max continuous_id)
  have hcm : MemLp (fun x => scalarClip N (f x)) 2 μ :=
    MemLp.of_bound (hccont.comp_aestronglyMeasurable hf.aestronglyMeasurable) N
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using (scalarClip_bounds hN (f x)).1)
  have hi : Integrable (fun x => f x * q x) μ := memLp_one_iff_integrable.mp (hf.mul hqm)
  have hci : Integrable (fun x => scalarClip N (f x) * q x) μ :=
    memLp_one_iff_integrable.mp (hcm.mul hqm)
  rw [← integral_sub hi hci, ← integral_const_mul]
  calc
    _ ≤ ∫ x, |f x * q x - scalarClip N (f x) * q x| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := by
      apply integral_mono (hi.sub hci).abs (hf.integrable_sq.const_mul (B / N))
      intro x
      change |f x * q x - scalarClip N (f x) * q x| ≤ B / N * f x ^ 2
      rw [← sub_mul, abs_mul]
      have ht : |f x - scalarClip N (f x)| ≤ f x ^ 2 / N :=
        (le_div_iff₀ hN).mpr (by simpa only [mul_comm] using (scalarClip_bounds hN (f x)).2)
      calc
        _ ≤ (f x ^ 2 / N) * B :=
          mul_le_mul ht (hqb x) (abs_nonneg _) (div_nonneg (sq_nonneg _) hN.le)
        _ = _ := by ring


/-- Actual graph-law convergence and an L2 bound imply weak scalar pairings
against every bounded continuous spatial test through the same maps. -/
theorem tendsto_scalar_testing_of_graph_and_L2_bound
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) (v : ∀ n, X n → ℝ)
    (hvm : ∀ n, Measurable (v n))
    (hv : ∀ n, MemLp (v n) 2 (σ n : Measure (X n)))
    (ν : FiniteMeasure Y) (u : Y → ℝ) (hum : Measurable u)
    (hu : MemLp u 2 (ν : Measure Y))
    (hgraph : Tendsto (fun n => (σ n).map (fun x => (F n x, v n x))) atTop
      (𝓝 (ν.map (fun y => (y, u y)))))
    {C : ℝ} (hC : ∀ n, (∫ x, v n x ^ 2 ∂(σ n : Measure (X n))) ≤ C)
    (ψ : Y →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, v n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y * ψ y ∂(ν : Measure Y))) := by
  have hC0 : 0 ≤ C := (integral_nonneg fun x => sq_nonneg (v 0 x)).trans (hC 0)
  let D := C + ∫ y, u y ^ 2 ∂(ν : Measure Y)
  have hDC : C ≤ D := le_add_of_nonneg_right (integral_nonneg fun y => sq_nonneg (u y))
  have hDU : (∫ y, u y ^ 2 ∂(ν : Measure Y)) ≤ D := le_add_of_nonneg_left hC0
  have hclipped (N : ℝ) (hN : 0 < N) :
      Tendsto (fun n => ∫ x, scalarClip N (v n x) * ψ (F n x)
        ∂(σ n : Measure (X n)))
        atTop (𝓝 (∫ y, scalarClip N (u y) * ψ y ∂(ν : Measure Y))) := by
    let Ψ : (Y × ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p => scalarClip N p.2 * ψ p.1)
      ((continuous_const.min (continuous_const.max continuous_snd)).mul
        (ψ.continuous.comp continuous_fst)) (N * ‖ψ‖) (by
          intro p
          rw [norm_mul]
          exact mul_le_mul
            (by simpa only [Real.norm_eq_abs] using (scalarClip_bounds hN p.2).1)
            (ψ.norm_coe_le_norm p.1) (norm_nonneg _) hN.le)
    have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hgraph Ψ
    have hsrc (n : ℕ) :
        (∫ p, Ψ p ∂((σ n).map (fun x => (F n x, v n x)) : Measure (Y × ℝ))) =
          ∫ x, scalarClip N (v n x) * ψ (F n x) ∂(σ n : Measure (X n)) :=
      integral_map ((hF n).prodMk (hvm n)).aemeasurable Ψ.continuous.aestronglyMeasurable
    have htgt : (∫ p, Ψ p ∂(ν.map (fun y => (y, u y)) : Measure (Y × ℝ))) =
        ∫ y, scalarClip N (u y) * ψ y ∂(ν : Measure Y) :=
      integral_map (measurable_id.prodMk hum).aemeasurable Ψ.continuous.aestronglyMeasurable
    simpa only [hsrc, htgt] using ht
  have htail : Tendsto (fun j : ℕ => ‖ψ‖ * D / ((j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero, mul_one_div] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (‖ψ‖ * D)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := (htail.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).exists
  have hN : 0 < (j : ℝ) + 1 := by positivity
  have hsrc (n : ℕ) :
      |(∫ x, v n x * ψ (F n x) ∂(σ n : Measure (X n))) -
        ∫ x, scalarClip ((j : ℝ) + 1) (v n x) * ψ (F n x) ∂(σ n : Measure (X n))| < ε / 3 := by
    apply lt_of_le_of_lt (integral_scalarClip_error_le (hv n)
      (ψ.continuous.measurable.comp (hF n))
      (fun x => by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using ψ.norm_coe_le_norm (F n x)) hN)
    calc
      _ ≤ (‖ψ‖ / ((j : ℝ) + 1)) * D :=
        mul_le_mul_of_nonneg_left ((hC n).trans hDC) (div_nonneg (norm_nonneg _) hN.le)
      _ = ‖ψ‖ * D / ((j : ℝ) + 1) := by ring
      _ < _ := hj
  have htgt : |(∫ y, u y * ψ y ∂(ν : Measure Y)) -
      ∫ y, scalarClip ((j : ℝ) + 1) (u y) * ψ y ∂(ν : Measure Y)| < ε / 3 := by
    apply lt_of_le_of_lt (integral_scalarClip_error_le hu ψ.continuous.measurable
      (fun y => by simpa only [Real.norm_eq_abs] using ψ.norm_coe_le_norm y) hN)
    calc
      _ ≤ (‖ψ‖ / ((j : ℝ) + 1)) * D :=
        mul_le_mul_of_nonneg_left hDU (div_nonneg (norm_nonneg _) hN.le)
      _ = ‖ψ‖ * D / ((j : ℝ) + 1) := by ring
      _ < _ := hj
  filter_upwards [Metric.tendsto_nhds.mp (hclipped ((j : ℝ) + 1) hN) (ε / 3)
    (by linarith)] with n hn
  simp only [Real.dist_eq] at hn ⊢
  have htri := abs_sub_le
    (∫ x, v n x * ψ (F n x) ∂(σ n : Measure (X n)))
    (∫ x, scalarClip ((j : ℝ) + 1) (v n x) * ψ (F n x) ∂(σ n : Measure (X n)))
    (∫ y, u y * ψ y ∂(ν : Measure Y))
  have htri' := abs_sub_le
    (∫ x, scalarClip ((j : ℝ) + 1) (v n x) * ψ (F n x) ∂(σ n : Measure (X n)))
    (∫ y, scalarClip ((j : ℝ) + 1) (u y) * ψ y ∂(ν : Measure Y))
    (∫ y, u y * ψ y ∂(ν : Measure Y))
  rw [abs_sub_comm (∫ y, scalarClip ((j : ℝ) + 1) (u y) * ψ y ∂(ν : Measure Y))] at htri'
  linarith [hsrc n]


/-- Graph-law and scalar norm convergence determine the L2 error against each
bounded continuous approximant on the limit space. -/
theorem tendsto_scalar_sq_error_of_graph_and_norm
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) (v : ∀ n, X n → ℝ)
    (hvm : ∀ n, Measurable (v n))
    (hv : ∀ n, MemLp (v n) 2 (σ n : Measure (X n)))
    (ν : FiniteMeasure Y) (u : Y → ℝ) (hum : Measurable u)
    (hu : MemLp u 2 (ν : Measure Y))
    (hgraph : Tendsto (fun n => (σ n).map (fun x => (F n x, v n x))) atTop
      (𝓝 (ν.map (fun y => (y, u y)))))
    (hnorm : Tendsto (fun n => ∫ x, v n x ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y ^ 2 ∂(ν : Measure Y)))) (ψ : Y →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, (v n x - ψ (F n x)) ^ 2 ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, (u y - ψ y) ^ 2 ∂(ν : Measure Y))) := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hnorm).bddAbove
  have hpair := tendsto_scalar_testing_of_graph_and_L2_bound σ F hF v hvm hv ν u hum hu
    hgraph (fun n => hC (mem_range_self n)) ψ
  have hweak : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) := by
    have ht := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hgraph
      (continuous_fst : Continuous (Prod.fst : Y × ℝ → Y))
    have hsrc (n : ℕ) : ((σ n).map (fun x => (F n x, v n x))).map Prod.fst =
        (σ n).map (F n) := by
      apply FiniteMeasure.toMeasure_injective
      simp only [FiniteMeasure.toMeasure_map, Measure.map_map measurable_fst
        ((hF n).prodMk (hvm n)), Function.comp_def]
    have htgt : (ν.map (fun y => (y, u y))).map Prod.fst = ν := by
      apply FiniteMeasure.toMeasure_injective
      simp only [FiniteMeasure.toMeasure_map]
      exact (Measure.map_map measurable_fst (measurable_id.prodMk hum)).trans
        (Measure.map_id)
    simpa only [hsrc, htgt] using ht
  exact FiniteMeasure.tendsto_integral_sq_sub_pullback_of_weak_and_norm
    σ F hF hweak u v hu hv hnorm ψ hpair

end RicciFlow.Analysis.Estimates

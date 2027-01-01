import Continuation.DiracGaussianApproximation.GaussianApproximation

/-! Finite heat-polynomial coefficients retain only their actual zeroth center value. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace GaussianFourier
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance modelBorel : MeasurableSpace V := borel V
private local instance modelBorelSpace : BorelSpace V := ⟨rfl⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each positive-time heat Gaussian can multiply any integrable original target. -/
theorem integrable_heatGaussian4_smul {g : V → E} (hg : Integrable g)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun v : V =>
      ((4 * Real.pi * t) ^ (-2 : ℝ) * Real.exp (-‖v‖ ^ 2 / (4 * t))) • g v) := by
  apply hg.bdd_smul ((4 * Real.pi * t) ^ (-2 : ℝ))
  · exact (by fun_prop : Continuous (fun v : V =>
      (4 * Real.pi * t) ^ (-2 : ℝ) * Real.exp (-‖v‖ ^ 2 / (4 * t)))).aestronglyMeasurable
  · filter_upwards with v
    rw [Real.norm_of_nonneg (by positivity)]
    have he : Real.exp (-‖v‖ ^ 2 / (4 * t)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (by positivity) (-2))

private theorem heatPolynomial_integral_eq (g : ℕ → V → E) (N : ℕ)
    (hg : ∀ k ∈ Finset.range (N + 1), Integrable (g k)) {t : ℝ} (ht : 0 < t) :
    (∫ v : V, ((4 * Real.pi * t) ^ (-2 : ℝ) * Real.exp (-‖v‖ ^ 2 / (4 * t))) •
      ∑ k ∈ Finset.range (N + 1), t ^ k • g k v) =
      ∑ k ∈ Finset.range (N + 1), t ^ k •
        ∫ v : V, ((4 * Real.pi * t) ^ (-2 : ℝ) * Real.exp (-‖v‖ ^ 2 / (4 * t))) • g k v := by
  have he (v : V) :
      ((4 * Real.pi * t) ^ (-2 : ℝ) * Real.exp (-‖v‖ ^ 2 / (4 * t))) •
        ∑ k ∈ Finset.range (N + 1), t ^ k • g k v =
      ∑ k ∈ Finset.range (N + 1), t ^ k •
        (((4 * Real.pi * t) ^ (-2 : ℝ) * Real.exp (-‖v‖ ^ 2 / (4 * t))) • g k v) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact smul_comm _ _ _
  simp_rw [he]
  have hsum := integral_finsetSum (Finset.range (N + 1)) (fun k hk =>
    (integrable_heatGaussian4_smul (hg k hk) ht).smul (t ^ k))
  simpa only [Pi.smul_apply, integral_smul] using hsum

variable [CompleteSpace E]

/-- Genuine finite heat-polynomial Gaussian integrals converge to the zeroth coefficient at zero. -/
theorem tendsto_integral_heatGaussian4_polynomial (g : ℕ → V → E) (N : ℕ)
    (hg : ∀ k ∈ Finset.range (N + 1), Integrable (g k))
    (hc : ∀ k ∈ Finset.range (N + 1), ContinuousAt (g k) 0) :
    Tendsto (fun t : ℝ => ∫ v : V,
      ((4 * Real.pi * t) ^ (-2 : ℝ) * Real.exp (-‖v‖ ^ 2 / (4 * t))) •
        ∑ k ∈ Finset.range (N + 1), t ^ k • g k v) (𝓝[>] 0) (𝓝 (g 0 0)) := by
  have hsum := tendsto_finsetSum (Finset.range (N + 1)) (fun k hk =>
    ((continuousAt_id.pow k).tendsto.mono_left nhdsWithin_le_nhds).smul
      (tendsto_integral_heatGaussian4 (hg k hk) (hc k hk)))
  have hzero : (∑ k ∈ Finset.range (N + 1), (0 : ℝ) ^ k • g k 0) = g 0 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [zero_pow hk]
    · simp
  simp only [Pi.pow_apply, id_eq, hzero] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (heatPolynomial_integral_eq g N hg ht).symm

end GaussianFourier

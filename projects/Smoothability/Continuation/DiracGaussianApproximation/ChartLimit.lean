import Continuation.DiracGaussianApproximation.Localization
import Continuation.DiracGaussianApproximation.ChartIntegral

/-! Approximation through the genuine source, target, phase and density of a chart. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace GaussianFourier
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance modelBorel : MeasurableSpace V := borel V
private local instance modelBorelSpace : BorelSpace V := ⟨rfl⟩
variable {M E : Type*} [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integral_heatPolynomial_chart
    (e : OpenPartialHomeomorph V M) (μ : Measure M) (J : V → ℝ) (phase : M → ℝ)
    (hJ : ContinuousOn J e.source) (hJpos : ∀ v ∈ e.source, 0 ≤ J v)
    (hmap : Measure.map e ((volume.restrict e.source).withDensity
      (fun v => ENNReal.ofReal (J v))) = μ.restrict e.target)
    (hphase : ContinuousOn phase e.target)
    (hφ : ∀ v ∈ e.source, phase (e v) = (1 / 2 : ℝ) * ‖v‖ ^ 2)
    (g : ℕ → M → E) (N : ℕ)
    (hg : ∀ k ∈ Finset.range (N + 1), Continuous (g k))
    (hgs : ∀ k ∈ Finset.range (N + 1), tsupport (g k) ⊆ e.target) (t : ℝ) :
    (∫ y, ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
        Real.exp (-phase y / (2 * t))) • ∑ k ∈ Finset.range (N + 1), t ^ k • g k y ∂μ) =
      ∫ v : V, ((4 * Real.pi * t) ^ (-2 : ℝ) * Real.exp (-‖v‖ ^ 2 / (4 * t))) •
        ∑ k ∈ Finset.range (N + 1), t ^ k •
          e.source.indicator (fun w => J w • g k (e w)) v := by
  classical
  let Q := fun y => ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
    Real.exp (-phase y / (2 * t))) • ∑ k ∈ Finset.range (N + 1), t ^ k • g k y
  have hQc : ContinuousOn Q e.target :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (hphase.neg.div_const (2 * t))) |>.smul
        (continuousOn_finsetSum _ (fun k hk => continuousOn_const.smul (hg k hk).continuousOn))
  have hQz (y : M) (hy : y ∉ e.target) : Q y = 0 := by
    have hz : ∀ k ∈ Finset.range (N + 1), g k y = 0 := by
      intro k hk
      by_contra h
      exact hy (hgs k hk (subset_tsupport (g k) h))
    have hsum : (∑ k ∈ Finset.range (N + 1), t ^ k • g k y) = 0 :=
      Finset.sum_eq_zero (fun k hk => by rw [hz k hk, smul_zero])
    simp only [Q, hsum, smul_zero]
  rw [integral_eq_chart_pullback e μ J hJ hJpos hmap Q hQc hQz,
    ← integral_indicator e.open_source.measurableSet]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : v ∈ e.source
  · simp only [indicator_of_mem hv, Q, hφ v hv]
    have he : -((1 / 2 : ℝ) * ‖v‖ ^ 2) / (2 * t) = -‖v‖ ^ 2 / (4 * t) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [he, show -(4 : ℝ) / 2 = -2 by norm_num]
    rw [smul_comm (J v), Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)
  · simp only [indicator_of_notMem hv, smul_zero, Finset.sum_const_zero]

variable [CompleteSpace E]

/-- A finite heat polynomial with actual compactly supported coefficients converges through the
supplied chart to its original zeroth coefficient at the center. -/
theorem tendsto_integral_heatPolynomial_chart
    (e : OpenPartialHomeomorph V M) (μ : Measure M) (J : V → ℝ) (phase : M → ℝ)
    (h0 : (0 : V) ∈ e.source) (hJ : ContinuousOn J e.source)
    (hJpos : ∀ v ∈ e.source, 0 ≤ J v) (hJ0 : J 0 = 1)
    (hmap : Measure.map e ((volume.restrict e.source).withDensity
      (fun v => ENNReal.ofReal (J v))) = μ.restrict e.target)
    (hphase : ContinuousOn phase e.target)
    (hφ : ∀ v ∈ e.source, phase (e v) = (1 / 2 : ℝ) * ‖v‖ ^ 2)
    (g : ℕ → M → E) (N : ℕ)
    (hg : ∀ k ∈ Finset.range (N + 1), Continuous (g k))
    (hgc : ∀ k ∈ Finset.range (N + 1), HasCompactSupport (g k))
    (hgs : ∀ k ∈ Finset.range (N + 1), tsupport (g k) ⊆ e.target) :
    Tendsto (fun t : ℝ => ∫ y,
      ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) * Real.exp (-phase y / (2 * t))) •
        ∑ k ∈ Finset.range (N + 1), t ^ k • g k y ∂μ) (𝓝[>] 0) (𝓝 (g 0 (e 0))) := by
  classical
  let f := fun k => e.source.indicator (fun v => J v • g k (e v))
  have hf (k : ℕ) (hk : k ∈ Finset.range (N + 1)) :=
    continuous_integrable_chart_pullback e J hJ (g k) (hg k hk) (hgc k hk) (hgs k hk)
  have hlim := tendsto_integral_heatGaussian4_polynomial f N
    (fun k hk => (hf k hk).2.2) (fun k hk => (hf k hk).1.continuousAt)
  have hf0 : f 0 0 = g 0 (e 0) := by
    simp only [f, indicator_of_mem h0, hJ0, one_smul]
  rw [hf0] at hlim
  apply hlim.congr'
  exact Eventually.of_forall (fun t =>
    (integral_heatPolynomial_chart e μ J phase hJ hJpos hmap hphase hφ g N hg hgs t).symm)

end GaussianFourier

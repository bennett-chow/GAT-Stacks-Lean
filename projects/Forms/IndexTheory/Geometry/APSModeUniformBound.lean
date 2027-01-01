import IndexTheory.Geometry.APSCylinderUniformBounds

/-!
# Uniform bounds for APS mode kernels

One summable bound for the APS mode kernels and their `u`-derivatives, valid for all times in
`[t₀, 1]`.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

section ModeUniformBound
open SpectralEta Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- **Uniform domination of the APS mode kernels on a time interval `[t₀, 1]`.** For `0 < t₀ ≤ 1`
one summable `m` dominates `|k_{λ_i}(τ,u,v)|`, `|k^adj_{λ_i}(τ,u,v)|` and their `u`-derivatives,
times `√(|φ_i(y)|² |φ_i(y')|²)`, for all `τ ∈ [t₀, 1]` and `u, v ≥ 0` (no Gaussian factor). -/
theorem exists_apsMode_uniform_le (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) :
    ∃ m : evenSigIdx g o → ℝ, Summable m ∧ (∀ i, 0 ≤ m i) ∧
      ∀ i τ, t₀ ≤ τ → τ ≤ 1 → ∀ u v y y', 0 ≤ u → 0 ≤ v →
        |apsHeatKernel (evenSigEigenvalue g o i) τ u v| *
            Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤ m i ∧
        |apsHeatKernelAdj (evenSigEigenvalue g o i) τ u v| *
            Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤ m i ∧
        |apsHeatKernelDu (evenSigEigenvalue g o i) τ u v| *
            Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤ m i ∧
        |apsHeatKernelAdjDu (evenSigEigenvalue g o i) τ u v| *
            Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤ m i := by
  obtain ⟨q, B, hB, hρ⟩ := exists_evenModeDensity_le_poly g o
  obtain ⟨-, -, -, ⟨c, hc, hgap⟩, ⟨σ, hσ0, hσ⟩⟩ := evenSigEigenvalue_spec g o
  have hfin : Finite {i // evenSigEigenvalue g o i = 0} :=
    (evenSigEigenvalue_fiber_finite g o 0).to_subtype
  set lam := evenSigEigenvalue g o
  obtain ⟨K, n, -, hS⟩ := exists_tsum_modePoly_heat_le lam hc hgap hσ0 hσ (q + 1)
  obtain ⟨hsum, -⟩ := hS t₀ ht₀ ht₀1
  refine ⟨fun i => 4 * B * (1 / t₀) * ((lam i ^ 2 + 2) ^ (q + 1) * Real.exp (-(lam i ^ 2) * t₀)),
    hsum.mul_left _, fun i => by positivity, fun i τ hτ hτ1 u v y y' hu hv => ?_⟩
  have hτ0 : 0 < τ := lt_of_lt_of_le ht₀ hτ
  set A := lam i ^ 2 + 2 with hA
  have hX : (1 : ℝ) ≤ A := by nlinarith [sq_nonneg (lam i)]
  have hD : Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤ B * A ^ q := by
    have hy := hρ i y
    have hy' := hρ i y'
    have h0 := evenModeDensity_nonneg g o i y
    have h0' := evenModeDensity_nonneg g o i y'
    rw [Real.sqrt_le_left (by positivity)]
    calc evenModeDensity g o i y * evenModeDensity g o i y' ≤ (B * A ^ q) * (B * A ^ q) :=
          mul_le_mul hy hy' h0' (h0.trans hy)
      _ = (B * A ^ q) ^ 2 := by ring
  have hE : Real.exp (-(lam i ^ 2) * τ) ≤ Real.exp (-(lam i ^ 2) * t₀) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hτ (sq_nonneg (lam i))
    linarith
  have hinv : 1 / τ ≤ 1 / t₀ := one_div_le_one_div_of_le ht₀ hτ
  have h1t : (1 : ℝ) ≤ 1 / t₀ := by rw [le_div_iff₀ ht₀]; linarith
  have hlam : |lam i| ≤ A := by nlinarith [sq_abs (lam i), abs_nonneg (lam i)]
  have hAt : A ≤ 1 / t₀ * A := le_mul_of_one_le_left (by positivity) h1t
  have htA : 1 / t₀ ≤ 1 / t₀ * A := le_mul_of_one_le_right (by positivity) hX
  have hsqτ : τ ≤ Real.sqrt τ := Real.le_sqrt_of_sq_le (by nlinarith)
  have hπ1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [Real.one_le_sqrt]
    linarith [Real.pi_gt_three]
  have h2τ : 2 * τ ≤ Real.sqrt (4 * Real.pi * τ) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have hc1 : 2 / Real.sqrt (4 * Real.pi * τ) + 2 * |lam i| ≤ 4 * (1 / t₀) * A := by
    have e1 : 2 / Real.sqrt (4 * Real.pi * τ) ≤ 1 / τ := by
      rw [div_le_div_iff₀ (by positivity) hτ0]
      linarith
    nlinarith
  have hc2 : 2 / (Real.sqrt τ * Real.sqrt (4 * Real.pi * τ)) + 2 * lam i ^ 2 +
      |lam i| / (Real.sqrt Real.pi * Real.sqrt τ) ≤ 4 * (1 / t₀) * A := by
    have hs : 2 * τ ≤ Real.sqrt τ * Real.sqrt (4 * Real.pi * τ) := by
      have h4 : 2 * Real.sqrt τ ≤ Real.sqrt (4 * Real.pi * τ) := by
        rw [show (4 : ℝ) * Real.pi * τ = (4 * Real.pi) * τ by ring,
          Real.sqrt_mul (by positivity)]
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg τ)
        apply Real.le_sqrt_of_sq_le
        nlinarith [Real.pi_gt_three]
      have := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg τ)
      nlinarith [Real.sq_sqrt hτ0.le]
    have e1 : 2 / (Real.sqrt τ * Real.sqrt (4 * Real.pi * τ)) ≤ 1 / τ := by
      rw [div_le_div_iff₀ (by positivity) hτ0]
      linarith
    have hpτ : τ ≤ Real.sqrt Real.pi * Real.sqrt τ := by
      have := mul_le_mul hπ1 hsqτ hτ0.le (by positivity)
      linarith
    have e2 : |lam i| / (Real.sqrt Real.pi * Real.sqrt τ) ≤ |lam i| / τ :=
      div_le_div_of_nonneg_left (abs_nonneg _) hτ0 hpτ
    have e3 : |lam i| / τ ≤ 1 / t₀ * A := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul hinv hlam (abs_nonneg _) (by positivity)
    nlinarith [sq_nonneg (lam i)]
  have hmain : ∀ k co G : ℝ, |k| ≤ co * Real.exp (-(lam i ^ 2) * τ) * G → 0 ≤ co →
      co ≤ 4 * (1 / t₀) * A → 0 ≤ G → G ≤ 1 →
      |k| * Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤
        4 * B * (1 / t₀) * (A ^ (q + 1) * Real.exp (-(lam i ^ 2) * t₀)) := by
    intro k co G hk hco0 hco hG0 hG1
    have hBA : 0 ≤ B * A ^ q := by positivity
    calc |k| * Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y')
        ≤ (co * Real.exp (-(lam i ^ 2) * τ) * G) * (B * A ^ q) :=
          mul_le_mul hk hD (Real.sqrt_nonneg _) (by positivity)
      _ ≤ (4 * (1 / t₀) * A * Real.exp (-(lam i ^ 2) * t₀) * 1) * (B * A ^ q) := by
          apply mul_le_mul_of_nonneg_right _ hBA
          exact mul_le_mul (mul_le_mul hco hE (Real.exp_pos _).le (by positivity)) hG1 hG0
            (by positivity)
      _ = 4 * B * (1 / t₀) * (A ^ (q + 1) * Real.exp (-(lam i ^ 2) * t₀)) := by
          rw [pow_succ]; ring
  have hg4 : Real.exp (-(u - v) ^ 2 / (4 * τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hg8 : Real.exp (-(u - v) ^ 2 / (8 * τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  refine ⟨hmain _ _ _ (abs_apsHeatKernel_le (lam i) hτ0 hu hv) (by positivity) hc1
      (Real.exp_pos _).le hg4,
    hmain _ _ _ (abs_apsHeatKernelAdj_le (lam i) hτ0 hu hv) (by positivity) hc1
      (Real.exp_pos _).le hg4,
    hmain _ _ _ (abs_apsHeatKernelDu_le (lam i) hτ0 hu hv) (by positivity) hc2
      (Real.exp_pos _).le hg8,
    hmain _ _ _ (abs_apsHeatKernelAdjDu_le (lam i) hτ0 hu hv) (by positivity) hc2
      (Real.exp_pos _).le hg8⟩

end ModeUniformBound

end IndexTheory

import Continuation.DiracGaussianResidual.Polynomial
import Continuation.DiracGaussianResidual.GaussianLaplacian

/-! The exact residual of the finite Gaussian polynomial for the original operators. -/
noncomputable section
open Bundle Manifold DifferentialGeometry Filter Set TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Analysis.HeatEquation

private theorem scalar_time_power (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    (k : ℝ) * t ^ (k - 1) = (k : ℝ) * t ^ k / t := by
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel, pow_succ]; field_simp

private theorem residual_term {W : Type*} [AddCommGroup W] [Module ℝ W]
    (d e l t : ℝ) (k : ℕ) (A R L : W) (ht : t ≠ 0) :
    ((e / (2 * t ^ 2) - d / (2 * t)) * t ^ k + (k : ℝ) * t ^ (k - 1)) • A -
      t ^ k • (L - t⁻¹ • R + (e / (2 * t ^ 2) - l / (2 * t)) • A) =
      (t ^ k / t) • (R + ((k : ℝ) + (l - d) / 2) • A) - t ^ k • L := by
  rw [scalar_time_power k ht]
  have ha : (e / (2 * t ^ 2) - d / (2 * t)) * t ^ k + (k : ℝ) * t ^ k / t -
      t ^ k * (e / (2 * t ^ 2) - l / (2 * t)) =
      (t ^ k / t) * ((k : ℝ) + (l - d) / 2) := by ring
  simp only [smul_sub, smul_add, smul_smul]
  rw [div_eq_mul_inv] at ha ⊢
  module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The Gaussian polynomial has precisely its last source as residual when its
specified coefficients solve the covariant transport recurrence. The eikonal
and transport equations are explicit hypotheses of this general engine. -/
theorem bundleGaussianPolynomial_residual_of_transport
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ y, V y →L[ℝ] V y) (d : ℝ) (e : M → ℝ)
    (a : ℕ → ∀ y, V y) (N : ℕ) {q : M}
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e q)
    (ha : ∀ k ≤ N, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (a k)) q)
    : let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    inner ℝ (mgradient I e q) (mgradient I e q) = 2 * e q →
    (∀ k ≤ N,
      cov (a k) q (mgradient I e q) +
        ((k : ℝ) + (laplaceBeltrami I e q - d) / 2) • a k q =
          match k with
          | 0 => 0
          | j + 1 => rawBundleConnLap g cov (a j) q - K q (a j q))
    → ∀ {t : ℝ}, 0 < t →
    deriv (fun s => bundleGaussianPolynomial d e a N s q) t -
        (rawBundleConnLap g cov (bundleGaussianPolynomial d e a N t) q -
          K q (bundleGaussianPolynomial d e a N t q)) =
      (-((4 * Real.pi * t) ^ (-d / 2) * Real.exp (-e q / (2 * t))) * t ^ N) •
        (rawBundleConnLap g cov (a N) q - K q (a N q)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro heik htransport t ht
  classical
  let c : ℝ := (4 * Real.pi * t) ^ (-d / 2)
  let G : ℝ := c * Real.exp (-e q / (2 * t))
  let l : ℝ := laplaceBeltrami I e q
  let L := fun k => rawBundleConnLap g cov (a k) q - K q (a k q)
  let R := fun k => cov (a k) q (mgradient I e q)
  let S := fun k y => (c * Real.exp (-e y / (2 * t)) * t ^ k) • a k y
  have hS (k) (hk : k ≤ N) : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (S k)) q :=
    ((contMDiffAt_const.mul (Real.contDiff_exp.contMDiff.contMDiffAt.comp q
      (he.neg.div_const (2 * t)))).mul contMDiffAt_const).smul_section (ha k hk)
  have hsum : bundleGaussianPolynomial d e a N t = fun y =>
      ∑ k ∈ Finset.range (N + 1), S k y := by
    funext y
    simp only [bundleGaussianPolynomial, Finset.smul_sum, smul_smul, S, c]
  have hL (k) (hk : k ≤ N) : rawBundleConnLap g cov (S k) q - K q (S k q) =
      G • (t ^ k • (L k - t⁻¹ • R k +
        (e q / (2 * t ^ 2) - l / (2 * t)) • a k q)) := by
    have hfun : S k = fun y => ((c * t ^ k) * Real.exp (-e y / (2 * t))) • a k y := by
      funext y
      dsimp only [S]
      congr 1
      ring
    rw [hfun, rawBundleConnLap_gaussian_smul g cov he (ha k hk) heik (c * t ^ k) ht.ne']
    simp only [map_smul, G, L, R, l, smul_smul]
    module
  have hLap : rawBundleConnLap g cov (bundleGaussianPolynomial d e a N t) q -
      K q (bundleGaussianPolynomial d e a N t q) =
        ∑ k ∈ Finset.range (N + 1), G • (t ^ k • (L k - t⁻¹ • R k +
          (e q / (2 * t ^ 2) - l / (2 * t)) • a k q)) := by
    rw [hsum, rawBundleConnLap_finset_sum_at g cov hc _ S
      (fun k hk => hS k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))), map_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    exact hL k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  let P : ℕ → V q := fun k => match k with | 0 => 0 | j + 1 => t ^ j • L j
  have hterm (k) (hk : k ≤ N) :
      ((e q / (2 * t ^ 2) - d / (2 * t)) * t ^ k + (k : ℝ) * t ^ (k - 1)) • a k q -
        t ^ k • (L k - t⁻¹ • R k + (e q / (2 * t ^ 2) - l / (2 * t)) • a k q) =
          P k - P (k + 1) := by
    rw [residual_term d (e q) l t k (a k q) (R k) (L k) ht.ne']
    rw [show R k + ((k : ℝ) + (l - d) / 2) • a k q =
      (match k with | 0 => 0 | j + 1 => L j) from by cases k <;> exact htransport _ hk]
    have hstep : (t ^ k / t) • (match k with | 0 => (0 : V q) | j + 1 => L j) = P k := by
      cases k with
      | zero => simp [P]
      | succ k => simp only [P, pow_succ, mul_div_cancel_right₀ _ ht.ne']
    rw [hstep]
  rw [(hasDerivAt_bundleGaussianPolynomial d e a N q ht).deriv, hLap]
  change G • (_ • (∑ k ∈ Finset.range (N + 1), t ^ k • a k q) +
    ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * t ^ (k - 1)) • a k q) - _ = _
  simp only [Finset.smul_sum, smul_add, smul_smul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  have hcomb : ∀ k ∈ Finset.range (N + 1),
      (G * ((e q / (2 * t ^ 2) - d / (2 * t)) * t ^ k)) • a k q +
        (G * ((k : ℝ) * t ^ (k - 1))) • a k q -
        (G * t ^ k) • (L k - t⁻¹ • R k +
          (e q / (2 * t ^ 2) - l / (2 * t)) • a k q) = G • (P k - P (k + 1)) := by
    intro k hk
    rw [← hterm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    module
  have hcomb' := Finset.sum_congr rfl hcomb
  simp only [smul_add, smul_smul, mul_assoc] at hcomb'
  rw [hcomb', ← Finset.smul_sum, Finset.sum_range_sub']
  simp only [P, zero_sub, smul_neg, smul_smul, G, c, L, neg_smul, neg_mul]

end DifferentialGeometry.Analysis.HeatEquation

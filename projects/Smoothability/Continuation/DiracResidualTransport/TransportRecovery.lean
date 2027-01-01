import Continuation.DiracResidualTransport.ResidualSum
import Continuation.DiracGaussianResidual.Residual
import Mathlib.Tactic.LinearCombination

/-! Exact transport equations recovered from the same finite Gaussian residuals. -/
noncomputable section
open Bundle Manifold DifferentialGeometry Filter Set TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Analysis.HeatEquation

private theorem transport_of_weighted_prefix_residuals
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T L : ℕ → W) {t : ℝ} (ht : t ≠ 0)
    (h : ∀ N, (∑ k ∈ Finset.range (N + 1),
      ((t ^ k / t) • T k - t ^ k • L k)) = -(t ^ N • L N)) :
    ∀ k, T k = match k with | 0 => 0 | j + 1 => L j := by
  intro k
  cases k with
  | zero =>
    have h0 := h 0
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_div, one_smul] at h0
    have hz : t⁻¹ • T 0 = 0 := by linear_combination (norm := module) h0
    exact (smul_eq_zero.mp hz).resolve_left (inv_ne_zero ht)
  | succ k =>
    have hs := h (k + 1)
    rw [Finset.sum_range_succ, h k] at hs
    have hp : t ^ (k + 1) / t = t ^ k := by rw [pow_succ, mul_div_cancel_right₀ _ ht]
    rw [hp] at hs
    apply smul_right_injective W (pow_ne_zero k ht)
    linear_combination (norm := module) hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Exact last-source residual identities for every finite prefix, at any one
positive time, force the original coefficient transport equations. -/
theorem bundleGaussianPolynomial_transport_of_residuals
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ y, V y →L[ℝ] V y) (d : ℝ) (e : M → ℝ)
    (a : ℕ → ∀ y, V y) {q : M}
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e q)
    (ha : ∀ k, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (a k)) q) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    inner ℝ (mgradient I e q) (mgradient I e q) = 2 * e q →
    ∀ {t : ℝ}, 0 < t →
    (∀ N,
      deriv (fun u => bundleGaussianPolynomial d e a N u q) t -
        (rawBundleConnLap g cov (bundleGaussianPolynomial d e a N t) q -
          K q (bundleGaussianPolynomial d e a N t q)) =
        (-((4 * Real.pi * t) ^ (-d / 2) * Real.exp (-e q / (2 * t))) * t ^ N) •
          (rawBundleConnLap g cov (a N) q - K q (a N q))) →
    ∀ k, cov (a k) q (mgradient I e q) +
      ((k : ℝ) + (laplaceBeltrami I e q - d) / 2) • a k q =
        match k with | 0 => 0 | j + 1 => rawBundleConnLap g cov (a j) q - K q (a j q) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro heik t ht hr
  let G := (4 * Real.pi * t) ^ (-d / 2) * Real.exp (-e q / (2 * t))
  have hG : G ≠ 0 := ne_of_gt (by dsimp only [G]; positivity)
  apply transport_of_weighted_prefix_residuals
    (fun k => cov (a k) q (mgradient I e q) +
      ((k : ℝ) + (laplaceBeltrami I e q - d) / 2) • a k q)
    (fun k => rawBundleConnLap g cov (a k) q - K q (a k q)) ht.ne'
  intro N
  have h := (bundleGaussianPolynomial_residual_eq_sum g cov K d e a N he
    (fun k _ => ha k) heik ht).symm.trans (hr N)
  apply smul_right_injective (V q) hG
  simpa only [G, smul_neg, smul_smul, neg_smul, neg_mul] using h

/-- For an eikonal phase, the original transport equations are equivalent to the
exact last-source residual formula at every finite order and every positive time. -/
theorem bundleGaussianPolynomial_transport_iff_residuals
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ y, V y →L[ℝ] V y) (d : ℝ) (e : M → ℝ)
    (a : ℕ → ∀ y, V y) {q : M}
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e q)
    (ha : ∀ k, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (a k)) q) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    inner ℝ (mgradient I e q) (mgradient I e q) = 2 * e q →
    ((∀ k, cov (a k) q (mgradient I e q) +
      ((k : ℝ) + (laplaceBeltrami I e q - d) / 2) • a k q =
        match k with | 0 => 0 | j + 1 => rawBundleConnLap g cov (a j) q - K q (a j q)) ↔
    ∀ N (t : ℝ), 0 < t →
      deriv (fun u => bundleGaussianPolynomial d e a N u q) t -
        (rawBundleConnLap g cov (bundleGaussianPolynomial d e a N t) q -
          K q (bundleGaussianPolynomial d e a N t q)) =
        (-((4 * Real.pi * t) ^ (-d / 2) * Real.exp (-e q / (2 * t))) * t ^ N) •
          (rawBundleConnLap g cov (a N) q - K q (a N q))) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro heik
  constructor
  · intro htr N t ht
    exact bundleGaussianPolynomial_residual_of_transport g cov K d e a N he
      (fun k _ => ha k) heik (fun k _ => htr k) ht
  · intro hr
    exact bundleGaussianPolynomial_transport_of_residuals g cov K d e a he ha heik
      (by norm_num : (0 : ℝ) < 1) (fun N => hr N 1 (by norm_num))

end DifferentialGeometry.Analysis.HeatEquation

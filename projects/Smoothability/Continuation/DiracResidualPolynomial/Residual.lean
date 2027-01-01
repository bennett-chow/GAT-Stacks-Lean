import Continuation.DiracGaussianIteration.Conjugation
import Continuation.DiracGaussianResidual.Polynomial
import Continuation.DiracGaussianResidual.Linearity

/-! A nonsingular coefficient expression for the rescaled finite Gaussian heat residual. -/

noncomputable section

open Bundle TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.HeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The nonsingular coefficient expression for the rescaled Gaussian heat residual.
It uses the given coefficient family and original connection Laplacian, at all real times. -/
def bundleGaussianResidualCoefficient (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) (K : ∀ x, V x →L[ℝ] V x)
    (d : ℝ) (e : M → ℝ) (a : ℕ → ∀ x, V x) (N : ℕ) (t : ℝ) (q : M) : V q :=
  (e q / 2 - d / 2 * t) • (∑ k ∈ Finset.range (N + 1), t ^ k • a k q) +
    t ^ 2 • (∑ k ∈ Finset.range (N + 1), ((k : ℝ) * t ^ (k - 1)) • a k q) -
      eikonalGaussianConnLap g cov K e t
        (fun y => ∑ k ∈ Finset.range (N + 1), t ^ k • a k y) q

/-- Multiplying the complete Gaussian heat residual by `t²` leaves the original
Gaussian prefactor times a nonsingular coefficient expression. No transport
recurrence or positivity of the phase is assumed; the exact eikonal identity is required. -/
theorem bundleGaussianPolynomial_residual_rescale
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ x, V x →L[ℝ] V x) (d : ℝ) (e : M → ℝ)
    (a : ℕ → ∀ x, V x) (N : ℕ) {q : M}
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e q)
    (ha : ∀ k ≤ N, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (a k)) q) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    inner ℝ (mgradient I e q) (mgradient I e q) = 2 * e q →
    ∀ {t : ℝ}, 0 < t →
      t ^ 2 • (deriv (fun u => bundleGaussianPolynomial d e a N u q) t -
        (rawBundleConnLap g cov (bundleGaussianPolynomial d e a N t) q -
          K q (bundleGaussianPolynomial d e a N t q))) =
        ((4 * Real.pi * t) ^ (-d / 2) * Real.exp (-e q / (2 * t))) •
          bundleGaussianResidualCoefficient g cov K d e a N t q := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro heik t ht
  let c := (4 * Real.pi * t) ^ (-d / 2)
  let σ := fun y => ∑ k ∈ Finset.range (N + 1), t ^ k • a k y
  let G := fun y => Real.exp (-e y / (2 * t))
  have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) q :=
    ContMDiffAt.sum_section fun k hk =>
      contMDiffAt_const.smul_section (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hGσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (T% (fun y => G y • σ y)) q :=
    (Real.contDiff_exp.contMDiff.contMDiffAt.comp q
      (he.neg.div_const (2 * t))).smul_section hσ
  have hP : bundleGaussianPolynomial d e a N t = c • (fun y => G y • σ y) := by
    funext y
    simp only [bundleGaussianPolynomial, Pi.smul_apply, smul_smul, c, G, σ]
  have hL : rawBundleConnLap g cov (bundleGaussianPolynomial d e a N t) q -
      K q (bundleGaussianPolynomial d e a N t q) =
      c • (rawBundleConnLap g cov (fun y => G y • σ y) q - K q (G q • σ q)) := by
    rw [hP, rawBundleConnLap_const_smul_at g cov hc hGσ c]
    simp only [Pi.smul_apply, map_smul, smul_sub]
  have hB := eikonalGaussianConnLap_eq g cov K he hσ heik ht.ne'
  rw [(hasDerivAt_bundleGaussianPolynomial d e a N q ht).deriv, hL]
  rw [smul_sub, smul_comm (t ^ 2) c, hB]
  dsimp only [bundleGaussianResidualCoefficient]
  change t ^ 2 • ((c * G q) • _) - c • (G q • _) = (c * G q) • _
  simp only [smul_sub, smul_add, smul_smul]
  match_scalars <;> field_simp [ht.ne']

end DifferentialGeometry.Analysis.HeatEquation

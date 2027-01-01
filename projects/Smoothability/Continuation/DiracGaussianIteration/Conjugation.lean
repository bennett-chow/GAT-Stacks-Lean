import Continuation.DiracGaussianResidual.GaussianLaplacian

/-! Polynomial rescaling of Gaussian conjugation for an eikonal phase. -/

noncomputable section

open Bundle TauCeti.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The polynomial extension to time zero of `t² exp(e/2t) L exp(-e/2t)`
for an eikonal phase. The definition uses the original raw connection Laplacian;
the following theorem supplies its precise relation to `L = raw - K`. -/
def eikonalGaussianConnLap (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) (K : ∀ x, V x →L[ℝ] V x)
    (e : M → ℝ) (t : ℝ) (σ : ∀ x, V x) (x : M) : V x :=
  t ^ 2 • (rawBundleConnLap g cov σ x - K x (σ x)) -
    (t / 2) • rawBundleConnLap g cov (fun y => e y • σ y) x +
    (t * e x / 2) • rawBundleConnLap g cov σ x + (e x / 2) • σ x

/-- Exact Gaussian conjugation on C² germs for a phase satisfying the eikonal identity.
Neither positivity of the phase nor positivity of time is needed for this equality. -/
theorem eikonalGaussianConnLap_eq (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ x, V x →L[ℝ] V x) {e : M → ℝ} {σ : ∀ x, V x} {q : M}
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e q)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) q) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    inner ℝ (mgradient I e q) (mgradient I e q) = 2 * e q →
    ∀ {t : ℝ}, t ≠ 0 →
      t ^ 2 • (rawBundleConnLap g cov (fun y => Real.exp (-e y / (2 * t)) • σ y) q -
        K q (Real.exp (-e q / (2 * t)) • σ q)) =
        Real.exp (-e q / (2 * t)) • eikonalGaussianConnLap g cov K e t σ q := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro heik t ht
  have h := rawBundleConnLap_gaussian_smul g cov he hσ heik 1 ht
  simp only [one_mul] at h
  rw [h, eikonalGaussianConnLap, rawBundleConnLap_smul g cov he hσ]
  simp only [map_smul]
  match_scalars <;> field_simp [ht] <;> ring

end DifferentialGeometry.Geometry.Connection

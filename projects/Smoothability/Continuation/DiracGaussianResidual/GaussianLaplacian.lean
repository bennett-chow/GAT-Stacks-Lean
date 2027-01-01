import Continuation.DiracGaussianResidual.Linearity
import Continuation.DiracGaussianResidual.ScalarScaling
import Continuation.DiracLaplacianProduct.Exponential

/-! Gaussian conjugation for the original connection Laplacian and scalar phase. -/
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

/-- The raw Laplacian of a Gaussian-weighted section with an eikonal phase. -/
theorem rawBundleConnLap_gaussian_smul (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {e : M → ℝ} {σ : ∀ y, V y} {q : M}
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e q)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) q)
    : let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    inner ℝ (mgradient I e q) (mgradient I e q) = 2 * e q →
    ∀ (c : ℝ) {t : ℝ}, t ≠ 0 →
    rawBundleConnLap g cov (fun y => (c * Real.exp (-e y / (2 * t))) • σ y) q =
      (c * Real.exp (-e q / (2 * t))) •
        (rawBundleConnLap g cov σ q - t⁻¹ • cov σ q (mgradient I e q) +
          (e q / (2 * t ^ 2) - laplaceBeltrami I e q / (2 * t)) • σ q) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro heik c t ht
  let b : ℝ := -(2 * t)⁻¹
  have hbe : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => b * e y) q :=
    contMDiffAt_const.mul he
  have hexp : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (T% (fun y => Real.exp (b * e y) • σ y)) q :=
    (Real.contDiff_exp.contMDiff.contMDiffAt.comp q hbe).smul_section hσ
  have hform (y : M) : b * e y = -e y / (2 * t) := by dsimp only [b]; ring
  have hfun : (fun y => (c * Real.exp (-e y / (2 * t))) • σ y) =
      c • (fun y => Real.exp (b * e y) • σ y) := by
    funext y
    simp only [Pi.smul_apply, smul_smul, hform]
  rw [hfun, rawBundleConnLap_const_smul_at g cov hc hexp c,
    rawBundleConnLap_exp_smul g cov hbe hσ, laplaceBeltrami_const_mul_of_contMDiffAt he b]
  change c • Real.exp (b * e q) •
    (rawBundleConnLap g cov σ q + 2 • cov σ q (mgradient I (fun y => b * e y) q) +
      (b * laplaceBeltrami I e q +
        inner ℝ (mgradient I (fun y => b * e y) q) (mgradient I (fun y => b * e y) q)) • σ q) = _
  have hgrad : mgradient I (fun y => b * e y) q = b • mgradient I e q := by
    simpa only [mul_one, Function.comp_apply] using!
      mgradient_comp_hasDerivAt ((hasDerivAt_id (e q)).const_mul b)
        (he.mdifferentiableAt (by norm_num))
  rw [hgrad]
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
  rw [heik]
  rw [hform]
  have hb : 2 * b = -t⁻¹ := by dsimp only [b]; field_simp
  have hb2 : b * laplaceBeltrami I e q + b * (b * (2 * e q)) =
      e q / (2 * t ^ 2) - laplaceBeltrami I e q / (2 * t) := by
    dsimp only [b]
    field_simp
    ring
  simp only [smul_smul]
  rw [hb2]
  module

end DifferentialGeometry.Geometry.Connection

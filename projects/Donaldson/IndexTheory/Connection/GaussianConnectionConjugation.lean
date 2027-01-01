import IndexTheory.Connection.ConnectionLaplacianExponential
import IndexTheory.Connection.ConnectionLaplacianLinearity

/-! # Gaussian conjugation of a connection Laplacian with potential -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- The polynomial-in-time operator obtained by multiplying the Gaussian
conjugate of the connection Laplacian minus a potential by `t²`.
Its definition is valid and has no singular coefficients at time zero. -/
def gaussianConjugatedConnLap (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) (K : ∀ x, V x →L[ℝ] V x)
    (e : M → ℝ) (t : ℝ) (σ : ∀ x, V x) (x : M) : V x :=
  t ^ 2 • (rawBundleConnLap g cov σ x - K x (σ x)) -
    t • cov σ x (gradientFun g e x) +
    (g.inner x (gradientFun g e x) (gradientFun g e x) / 4 -
      t * laplacian (LeviCivita g) g e x / 2) • σ x

private theorem lap_scalar_mul (g : SmoothRiemannianMetric I M)
    {e : M → ℝ} {q : M} (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e q) (c : ℝ) :
    laplacian (LeviCivita g) g (fun y => c * e y) q =
      c * laplacian (LeviCivita g) g e q := by
  have hce : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => c * e y) q := contMDiffAt_const.mul he
  have heS : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% e) q :=
    (contMDiffAt_section (F := ℝ) (E := Trivial M ℝ) q).mpr he
  rw [← rawBundleConnLap_trivial_eq_laplacian g hce,
    ← rawBundleConnLap_trivial_eq_laplacian g he]
  exact rawBundleConnLap_const_smul_at g (CovariantDerivative.trivial I M ℝ)
    inferInstance heS c

/-- The rescaled Gaussian conjugation identity requires only C² germs.
No eikonal identity or nonnegativity of the phase is needed for this equality. -/
theorem gaussianConjugatedConnLap_eq (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ x, V x →L[ℝ] V x) {e : M → ℝ} {σ : ∀ x, V x} {q : M}
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e q)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) q)
    {t : ℝ} (ht : t ≠ 0) :
    t ^ 2 • (rawBundleConnLap g cov (fun y => Real.exp (-e y / (2 * t)) • σ y) q -
      K q (Real.exp (-e q / (2 * t)) • σ q)) =
      Real.exp (-e q / (2 * t)) • gaussianConjugatedConnLap g cov K e t σ q := by
  let b : ℝ := -(2 * t)⁻¹
  have hbe : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => b * e y) q := contMDiffAt_const.mul he
  have hform (y : M) : b * e y = -e y / (2 * t) := by dsimp only [b]; ring
  have hfun : (fun y => Real.exp (-e y / (2 * t)) • σ y) =
      (fun y => Real.exp (b * e y) • σ y) := by simp only [hform]
  rw [hfun, rawBundleConnLap_exp_smul g cov hbe hσ, lap_scalar_mul g he b]
  change t ^ 2 • (Real.exp (b * e q) •
    (rawBundleConnLap g cov σ q + 2 • cov σ q (gradientFun g (b • e) q) +
      (b * laplacian (LeviCivita g) g e q +
        g.inner q (gradientFun g (b • e) q) (gradientFun g (b • e) q)) • σ q) -
      K q (Real.exp (-e q / (2 * t)) • σ q)) = _
  rw [gradientFun_const_smul g b (he.mdifferentiableAt (by norm_num))]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul, hform]
  unfold gaussianConjugatedConnLap
  match_scalars <;> first | ring1 | (dsimp only [b]; field_simp [ht] <;> ring)

end DifferentialGeometry.Geometry.Connection

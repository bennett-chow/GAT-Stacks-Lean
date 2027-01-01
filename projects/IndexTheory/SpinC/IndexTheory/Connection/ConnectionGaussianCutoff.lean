import IndexTheory.Connection.ConnectionLaplacianScalarProduct

/-! # The Gaussian-weighted cutoff commutator for a connection Laplacian -/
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

/-- The cutoff commutator of a Gaussian-weighted section has one additional
inverse-time factor. The remaining coefficient is the ordinary connection
Laplacian commutator, so its regularity requires no Gaussian differentiation. -/
theorem rawBundleConnLap_gaussian_cutoff_commutator
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {e χ : M → ℝ} {σ : ∀ y, V y} {q : M}
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e q)
    (hχ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 χ q)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) q) (t : ℝ) :
    rawBundleConnLap g cov (fun y => χ y • (Real.exp (-e y / (2 * t)) • σ y)) q -
      χ q • rawBundleConnLap g cov (fun y => Real.exp (-e y / (2 * t)) • σ y) q =
      Real.exp (-e q / (2 * t)) •
        (rawBundleConnLap g cov (fun y => χ y • σ y) q -
          χ q • rawBundleConnLap g cov σ q -
          (t⁻¹ * g.inner q (gradientFun g e q) (gradientFun g χ q)) • σ q) := by
  let G := fun y => Real.exp (-e y / (2 * t))
  let b : ℝ := -(2 * t)⁻¹
  have hform (y : M) : b * e y = -e y / (2 * t) := by dsimp only [b]; ring
  have hbe : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => b * e y) q := contMDiffAt_const.mul he
  have hG : ContMDiffAt I 𝓘(ℝ, ℝ) 2 G q :=
    Real.contDiff_exp.contMDiff.contMDiffAt.comp q (he.neg.div_const (2 * t))
  have hgrad : gradientFun g G q = (G q * b) • gradientFun g e q := by
    change gradientFun g (fun y => Real.exp (-e y / (2 * t))) q = _
    simp_rw [← hform]
    rw [gradientFun_comp g Real.differentiable_exp.differentiableAt
      (hbe.mdifferentiableAt (by norm_num))]
    rw [Real.deriv_exp]
    change Real.exp (b * e q) • gradientFun g (b • e) q = _
    rw [gradientFun_const_smul g b (he.mdifferentiableAt (by norm_num))]
    simp only [smul_smul, G, hform]
  have hd := congrArg (fun L : TangentSpace I q →L[ℝ] V q => L (gradientFun g χ q))
    (cov.isCovariantDerivativeOnUniv.leibniz
      (hσ.mdifferentiableAt (by norm_num)) (hG.mdifferentiableAt (by norm_num)))
  change cov (fun y => G y • σ y) q (gradientFun g χ q) =
    G q • cov σ q (gradientFun g χ q) +
      mvfderiv I G q (gradientFun g χ q) • σ q at hd
  rw [← inner_gradientFun, hgrad] at hd
  simp only [map_smul, _root_.smul_apply, smul_eq_mul] at hd
  change rawBundleConnLap g cov (fun y => χ y • (G y • σ y)) q -
    χ q • rawBundleConnLap g cov (fun y => G y • σ y) q = G q • _
  rw [rawBundleConnLap_smul g cov (σ := fun y => G y • σ y) hχ (hG.smul_section hσ),
    rawBundleConnLap_smul g cov hχ hσ, hd]
  match_scalars <;> ring1

end DifferentialGeometry.Geometry.Connection

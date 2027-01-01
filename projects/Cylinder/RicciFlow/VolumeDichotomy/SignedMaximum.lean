import RicciFlow.VolumeDichotomy.SignedRamp
import RicciFlow.VolumeDichotomy.ScalarTailCutoffCalculus
import RicciFlow.VolumeDichotomy.WeightedProduct

/-! # The homogeneous chain rule for the signed correction in §4 -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- For the actual ratio q = φ/a − k, smoothing the maximum of k a and φ
leaves the favorable term −a J''(q) |∇q|². The manuscript takes k = 1−ρ. -/
theorem calibrationOperator_signed_maximum (g : SmoothRiemannianMetric I M)
    (f a φ : C^∞⟮I, M; ℝ⟯) (ha : ∀ x, a x ≠ 0) (k : ℝ) {J : ℝ → ℝ}
    (hJ : ContDiff ℝ ∞ J) (x : M) :
    let q : C^∞⟮I, M; ℝ⟯ := ⟨fun y => φ y / a y - k, (φ.contMDiff.div₀ a.contMDiff ha).sub
      contMDiff_const⟩
    let b : C^∞⟮I, M; ℝ⟯ := ⟨fun y => J (q y), hJ.contMDiff.comp q.contMDiff⟩
    let θ := deriv J (q x)
    calibrationOperator g f (k • a + a*b) x =
      (k*(1-θ) + J (q x) - q x*θ)*calibrationOperator g f a x +
      θ*calibrationOperator g f φ x - a x*deriv (deriv J) (q x)*normGradSqFun g q x := by
  intro q b θ
  have hφ : φ = k • a + a*q := by
    ext y
    change φ y = k * a y + a y * (φ y / a y - k)
    field_simp [ha y]
    ring
  have hgrad : gradientFun g b x = θ • gradientFun g q x :=
    gradientFun_comp g (hJ.differentiable (by simp) (q x)) (q.contMDiff.mdifferentiableAt (by simp))
  have hlap := weightedLaplacian_smooth_scalar_comp g f q hJ x
  change weightedLaplacian g f b x = _ at hlap
  rw [hφ]
  simp only [calibrationOperator, weightedLaplacian_add, weightedLaplacian_const_smul,
    weightedLaplacian_mul, hlap]
  change gradFun g b x = θ • gradFun g q x at hgrad
  rw [hgrad]
  simp only [map_smul, smul_eq_mul]
  rw [show (k • a + a*b) x = k * a x + a x * J (q x) from rfl,
    show (k • a + a*q) x = k * a x + a x * q x from rfl,
    show b x = J (q x) from rfl]
  dsimp only [θ]
  ring

end RicciFlow.VolumeDichotomy

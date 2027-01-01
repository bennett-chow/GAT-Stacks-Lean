import Continuation.SignatureJacobianHessian.FirstJet
import Continuation.SignatureScalarHessian.All

/-! The full manifold Hessian of the original normalized inverse-square-root Jacobian. -/
noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open NormalCoordinates Exponential Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem normalJacobian_inv_sqrt_hessian_diagonal
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) :
    abstractHessian g (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹)
      p x x = (1 / 6 : ℝ) * Curvature.ricciTensor g p x x := by
  let f : M → ℝ := fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹
  let γ := radialCurve g p (x : E)
  have hp : γ 0 = p := radialCurve_zero g p x
  have hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f (γ 0) := by
    rw [hp]
    exact (contMDiffAt_normalJacobian_inv_sqrt_centre g p).of_le (by simp)
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 :=
    radialCurve_contMDiffAt2 g p x 0 (by
      simpa only [zero_smul, norm_zero] using expMapC2Radius_pos g p)
  have h := iteratedDeriv_two_eq_abstractHessian_add g hf hγ
  have hdf : mvfderiv I f (γ 0) = 0 := by
    rw [hp]
    exact mvfderiv_normalJacobian_inv_sqrt_centre g p
  dsimp only at h
  rw [hdf, zero_apply, add_zero] at h
  have hv : mfderiv 𝓘(ℝ, ℝ) I γ 0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) =
      (x : E) := Variation.radialCurve_velocity g p x
  rw [hv] at h
  have hbase : abstractHessian g f (γ 0) (x : E) (x : E) = abstractHessian g f p x x :=
    congrArg (fun q : M => abstractHessian g f q (x : E) (x : E)) hp
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), t • x ∈ (normalChartAt g p).target := by
    have hopen : IsOpen {t : ℝ | t • x ∈ (normalChartAt g p).target} :=
      (normalChartAt g p).open_target.preimage (continuous_id.smul continuous_const)
    apply hopen.mem_nhds
    change (0 : ℝ) • x ∈ (normalChartAt g p).target
    rw [zero_smul]
    exact zero_mem_normalChartAt_target g p
  have heq : (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => (Real.sqrt (normalJacobian g p (t • (x : E))))⁻¹) := by
    filter_upwards [hnear] with t ht
    exact congrArg (fun v : E => (Real.sqrt (normalJacobian g p v))⁻¹)
      (normalChartAt_expMap_smul g p (x : E) t ht)
  exact hbase.symm.trans (h.symm.trans ((heq.iteratedDeriv_eq 2).trans
    (second_derivative_normalJacobian_inv_sqrt_radial_zero g p x)))

theorem abstractHessian_normalJacobian_inv_sqrt_centre
    (g : SmoothRiemannianMetric I M) (p : M) :
    abstractHessian g (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹) p =
      (1 / 6 : ℝ) • Curvature.ricciTensor g p := by
  let f : M → ℝ := fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹
  have hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p :=
    (contMDiffAt_normalJacobian_inv_sqrt_centre g p).of_le (by simp)
  ext x y
  have hx := normalJacobian_inv_sqrt_hessian_diagonal g p x
  have hy := normalJacobian_inv_sqrt_hessian_diagonal g p y
  have hxy := normalJacobian_inv_sqrt_hessian_diagonal g p (x + y)
  have hs := abstractHessian_symm g hf x y
  have hr := Curvature.ricciTensor_symm g p x y
  simp only [map_add, add_apply] at hxy
  change abstractHessian g f p x y = (1 / 6 : ℝ) * Curvature.ricciTensor g p x y
  change abstractHessian g f p x x = _ at hx
  change abstractHessian g f p y y = _ at hy
  change abstractHessian g f p x x + abstractHessian g f p y x +
    (abstractHessian g f p x y + abstractHessian g f p y y) = _ at hxy
  linarith

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

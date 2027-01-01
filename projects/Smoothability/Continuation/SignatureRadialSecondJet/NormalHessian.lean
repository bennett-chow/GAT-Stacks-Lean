import Continuation.SignatureScalarHessian.All
import Continuation.SignatureJacobiEquation.Acceleration

/-! # Scalar Hessians in the actual exponential coordinates -/
noncomputable section
open Bundle Manifold DifferentialGeometry Set
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem scalar_exp_smooth (g : SmoothRiemannianMetric I M) {p : M} {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p) :
    ContDiffAt ℝ 2 (fun z : E => f (expMap g p (show TangentSpace I p from z))) 0 := by
  have he : ContMDiffAt 𝓘(ℝ, E) I 2
      (fun z : E => expMap g p (show TangentSpace I p from z)) 0 :=
    (expMap_contMDiffAt_infty_of_norm_lt_radius g p
      (by simpa only [norm_zero] using expMapC2Radius_pos g p)).of_le (by simp)
  have hf' : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f (expMap g p 0) := by
    simpa only [expMap_zero] using hf
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2
      (fun z : E => f (expMap g p (show TangentSpace I p from z))) (0 : E) :=
    hf'.comp (0 : E) he
  exact hc.contDiffAt

private theorem scalar_hessian_exp_diagonal
    (g : SmoothRiemannianMetric I M) {p : M} {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p) (X : TangentSpace I p) :
    abstractHessian g f p X X =
      fderiv ℝ (fderiv ℝ (fun z : E => f (expMap g p (show TangentSpace I p from z))))
        0 X X := by
  let x : E := X
  let F := fun z : E => f (expMap g p (show TangentSpace I p from z))
  let γ := radialCurve g p x
  have hp : γ 0 = p := VolumeComparison.radialCurve_zero g p x
  have hfγ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f (γ 0) := by
    rw [hp]
    exact hf
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 :=
    radialCurve_contMDiffAt2 g p x 0 (by
      rw [zero_smul, norm_zero]
      exact expMapC2Radius_pos g p)
  have h := iteratedDeriv_two_eq_abstractHessian_add g hfγ hγ
  have hx : extChartAt I (γ 0) (γ 0) ∈ interior ((extChartAt I (γ 0)).target : Set E) := by
    rw [(isOpen_extChartAt_target (γ 0)).interior_eq]
    exact mem_extChartAt_target (γ 0)
  have hacc : (LeviCivita g).derivAlongWithin γ
      (fun s => mfderiv 𝓘(ℝ, ℝ) I γ s ((NormedSpace.fromTangentSpace s).symm 1)) univ 0 = 0 := by
    rw [← covDerivAlong_eq_native g γ _ 0 hx (hγ.mdifferentiableAt (by simp))]
    exact covDerivAlong_radialCurve_velocity_eq_zero g p x
      (by
        rw [zero_smul]
        exact zero_mem_expDomain g p)
  dsimp only at h
  rw [hacc, map_zero, add_zero] at h
  have hv : mfderiv 𝓘(ℝ, ℝ) I γ 0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) =
      x := radialCurve_velocity g p x
  rw [hv] at h
  have hbase : abstractHessian g f (γ 0) x x = abstractHessian g f p X X :=
    congrArg (fun q : M => abstractHessian g f q x x) hp
  have hF : ContDiffAt ℝ 2 F ((0 : ℝ) • x) := by
    rw [zero_smul]
    exact scalar_exp_smooth g hf
  have hc := iteratedDeriv_vcomp_two hF
    (show ContDiffAt ℝ 2 (fun t : ℝ => t • x) 0 from contDiffAt_id.smul contDiffAt_const)
  have hd : deriv (fun t : ℝ => t • x) 0 = x :=
    (((hasDerivAt_id (0 : ℝ)).smul_const x).congr_deriv (one_smul ℝ x)).deriv
  have hdd : iteratedDeriv 2 (fun t : ℝ => t • x) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have heq : (fun t => deriv (fun s : ℝ => s • x) t) = fun _ => x := by
      funext t
      exact (((hasDerivAt_id t).smul_const x).congr_deriv (one_smul ℝ x)).deriv
    change deriv (fun t : ℝ => deriv (fun s : ℝ => s • x) t) 0 = 0
    rw [heq, deriv_const]
  rw [hd, hdd, zero_smul, map_zero, add_zero] at hc
  have hc' := hc.trans (iteratedFDeriv_two_apply F (0 : E) (fun _ : Fin 2 => x))
  exact hbase.symm.trans (h.symm.trans hc')

/-- At the center of the actual exponential chart, the ordinary second
derivative is the intrinsic scalar Levi–Civita Hessian. -/
theorem abstractHessian_eq_fderiv_fderiv_expMap
    (g : SmoothRiemannianMetric I M) {p : M} {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p) (X Y : TangentSpace I p) :
    abstractHessian g f p X Y =
      fderiv ℝ (fderiv ℝ (fun z : E => f (expMap g p (show TangentSpace I p from z))))
        0 X Y := by
  let B : E →L[ℝ] E →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ (fun z : E => f (expMap g p z))) (0 : E)
  let x : E := X
  let y : E := Y
  have hx := scalar_hessian_exp_diagonal g hf X
  have hy := scalar_hessian_exp_diagonal g hf Y
  have hxy := scalar_hessian_exp_diagonal g hf (X + Y)
  have hs := abstractHessian_symm g hf X Y
  have ht := (scalar_exp_smooth g hf).isSymmSndFDerivAt (by norm_num) x y
  have hB : B (x + y) (x + y) = B x x + B y x + (B x y + B y y) := by
    rw [B.map_add x y]
    simp only [add_apply, map_add]
  change abstractHessian g f p (X + Y) (X + Y) = B (x + y) (x + y) at hxy
  rw [hB] at hxy
  simp only [map_add, add_apply] at hxy
  change abstractHessian g f p X X = B x x at hx
  change abstractHessian g f p Y Y = B y y at hy
  change B x y = B y x at ht
  change abstractHessian g f p X Y = B x y
  linarith

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

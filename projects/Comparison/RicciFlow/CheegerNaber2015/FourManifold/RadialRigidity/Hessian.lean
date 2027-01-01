import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PoissonBochner
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.CurvatureNullity

/-! Equality in the radial Bochner estimate for a smooth squared-distance potential. -/
noncomputable section
open Set Manifold Filter
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {V : Type*} [TopologicalSpace V] {I : ModelWithCorners ℝ E V}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold I ∞ M] [T2Space M]

/-- Smoothness, the radial Poisson equation and the eikonal identity force the full tensorial
radial Hessian under nonnegative Ricci curvature on the open set. -/
theorem hessian_eq_twice_metric_of_radial_poisson (g : SmoothRiemannianMetric I M)
    {U : Set M} (hU : IsOpen U) {b : M → ℝ} (hb : ContMDiffOn I 𝓘(ℝ) ∞ b U)
    (hRic : ricciBoundedBelowOn g U 0)
    (hΔ : ∀ y ∈ U, laplacian (LeviCivita g) g b y = 2 * (Module.finrank ℝ E : ℝ))
    (hgrad : ∀ y ∈ U, normGradSqFun g b y = 4 * b y) {x : M} (hx : x ∈ U) :
    hessTensorAt g b x = (2 : ℝ) • metricTensor0S g x := by
  have hρ : (fun y => normGradSqFun g b y - 4 * b y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact sub_eq_zero.mpr (hgrad y hy)
  have hℒ := laplacian_congr_of_eventuallyEq (LeviCivita g) g
    (contMDiffAt_const.congr_of_eventuallyEq hρ) contMDiffAt_const hρ
  rw [laplacian_const] at hℒ
  have hh := radial_poisson_bochner_on g hU hb hΔ le_rfl (κ := 0) (by simpa using hRic) hx
  rw [hℒ, mul_zero,zero_mul,add_zero] at hh
  exact sub_eq_zero.mp ((normSq0S_eq_zero_iff g x 2 _).mp
    (le_antisymm hh (normSq0S_nonneg g x 2 _)))

omit [NeZero (Module.finrank ℝ E)] in
/-- A radial Hessian exactly twice the metric places the gradient in the curvature nullity.
This statement applies directly on the intrinsic open parameter manifold. -/
theorem riemannOp_grad_eq_zero_of_radial_hessian (g : SmoothRiemannianMetric I M) {b : M → ℝ}
    (hb : ContMDiff I 𝓘(ℝ) ∞ b) (hH : ∀ x, hessTensorAt g b x = (2 : ℝ) • metricTensor0S g x)
    (x : M) (v w : TangentSpace I x) : riemannOp (LeviCivita g) x v w (gradFun g b x) = 0 := by
  apply riemannOp_apply_eq_zero_of_covApply_eq_smul (cov := LeviCivita g)
    (LeviCivita_torsion_eq_zero g) (gradientFun_smooth g hb) (c := (2 : ℝ))
  intro y u
  apply metricFlatLinear_injective g y
  ext a
  change g.inner y ((LeviCivita g).toFun (fun z => gradFun g b z) y u) a =
    g.inner y ((2 : ℝ) • u) a
  rw [← hessFun_eq_cov_grad g hb y u a]
  have hh := congrArg (fun T : Tensor0SSpace 2 I y => T (vec2 (I := I) u a)) (hH y)
  simpa only [hessTensorAt_apply, smul_eq_mul, metricTensor0S_apply, map_smul, smul_apply,
    show vec2 (I := I) u a 0 = u from rfl, show vec2 (I := I) u a 1 = a from rfl] using hh

end DifferentialGeometry.FourManifold

import RicciFlow.CheegerNaber2015.CodimensionTwo.ProductCurvature.Busemann
import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.BusemannSmooth
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! Intrinsic smoothness and differential norms of the metric Euclidean factor coordinates. -/
noncomputable section
open Bundle Manifold Metric WithLp
open scoped Manifold ContDiff InnerProductSpace NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Topology
  Geometry.Riemannian Geometry.Riemannian.Geodesic

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [PreconnectedSpace M] [CompleteSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {Y : Type*} [MetricSpace Y]

/-- On a complete smooth manifold of nonnegative Ricci curvature admitting a metric
product isometry, each unit factor coordinate is smooth with vanishing intrinsic Hessian
and gradient of unit length. No smoothness is needed on the transverse space. -/
theorem euclideanFactor_unit_coordinate (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) (hRic : ∀ x (v : TangentSpace I x), 0 ≤ ricciTensor g x v v)
    (e : M ≃ᵢ WithLp 2 (F × Y)) (y : Y) {v : F} (hv : ‖v‖ = 1) :
    let f (x : M) := ⟪(e x).fst, v⟫_ℝ
    ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ x, hessFun g f x = 0 ∧
      g.inner x (gradientFun g f x) (gradientFun g f x) = 1 := by
  let γ := euclideanFactorLine e v y
  have he : (fun x => ⟪(e x).fst, v⟫_ℝ) = busemann (fun t : ℝ≥0 => γ t) :=
    funext fun x => (busemann_euclideanFactorLine e hv y x).symm
  change ContMDiff _ _ _ (fun x => ⟪(e x).fst, v⟫_ℝ) ∧ _
  rw [he]
  have hγ := isometry_euclideanFactorLine e hv y
  exact ⟨Geometry.Topology.busemann_contMDiff g hEnorm hRic hγ, fun x =>
    ⟨busemann_hessian_eq_zero g hEnorm hRic hγ x,
      (opposite_busemann_gradient_unit g hEnorm hRic hγ x).1⟩⟩

/-- The gradient of the projection in an arbitrary factor direction has exactly
the length of its defining vector. -/
theorem euclideanFactor_coordinate_smooth_norm (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) (hRic : ∀ x (v : TangentSpace I x), 0 ≤ ricciTensor g x v v)
    (e : M ≃ᵢ WithLp 2 (F × Y)) (y : Y) (v : F) :
    let f (x : M) := ⟪(e x).fst, v⟫_ℝ
    ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ x, g.inner x (gradientFun g f x) (gradientFun g f x) = ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · subst v
    simp only [inner_zero_right, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    refine ⟨contMDiff_const, fun x => ?_⟩
    change g.inner x (gradientFun g (fun _ => 0) x) (gradientFun g (fun _ => 0) x) = 0
    rw [gradientFun_const]; simp
  let w := (‖v‖⁻¹ : ℝ) • v
  have hw : ‖w‖ = 1 := norm_smul_inv_norm hv
  obtain ⟨hs, hgrad⟩ := euclideanFactor_unit_coordinate g hEnorm hRic e y hw
  let f (x : M) := ⟪(e x).fst, w⟫_ℝ
  have hfun : (fun x : M => ⟪(e x).fst, v⟫_ℝ) = ‖v‖ • f := by
    funext x
    simp [f, w, real_inner_smul_right, norm_ne_zero_iff.mpr hv]
  change ContMDiff I 𝓘(ℝ) ∞ (fun x => ⟪(e x).fst, v⟫_ℝ) ∧ _
  rw [hfun]
  refine ⟨?_, fun x => ?_⟩
  · change ContMDiff I 𝓘(ℝ) ∞ (fun x => ‖v‖ * f x)
    exact contMDiff_const.mul hs
  · rw [gradientFun_const_smul g _ (hs.mdifferentiableAt (by simp))]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [(hgrad x).2]; ring

end DifferentialGeometry

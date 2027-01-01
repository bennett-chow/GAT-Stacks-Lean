import RicciFlow.CheegerNaber2015.CodimensionTwo.ProductCurvature.Coordinates
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.CurvatureNullity
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Isometric Euclidean coordinate gradients lie in the ambient curvature nullity. -/
noncomputable section
open Bundle Manifold Metric WithLp
open scoped Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Topology
  Geometry.Riemannian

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

/-- At every point of the smooth product, the Euclidean-factor differential embeds
isometrically into the curvature nullity. The isometry is the gradient of the actual
linear projections of the given metric product coordinates. -/
theorem exists_isometric_euclideanFactor_gradients_in_curvature_nullity
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hRic : ∀ x (v : TangentSpace I x), 0 ≤ ricciTensor g x v v)
    (e : M ≃ᵢ WithLp 2 (F × Y)) (y : Y) (x : M) :
    ∃ T : F →ₗᵢ[ℝ] TangentSpace I x,
      (∀ v, T v = gradientFun g (fun z => ⟪(e z).fst, v⟫_ℝ) x) ∧
      ∀ v, ‖v‖ = 1 → ∀ a b, riemannOp (LeviCivita g) x a b (T v) = 0 := by
  let f (v : F) (z : M) := ⟪(e z).fst, v⟫_ℝ
  have hs (v : F) : ContMDiff I 𝓘(ℝ) ∞ (f v) :=
    (euclideanFactor_coordinate_smooth_norm g hEnorm hRic e y v).1
  let T : F →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun v => gradientFun g (f v) x
      map_add' := fun v w => by
        have hf : f (v + w) = fun z => f v z + f w z := funext fun z => inner_add_right _ _ _
        rw [hf, gradientFun_add g ((hs v).mdifferentiableAt (by simp))
          ((hs w).mdifferentiableAt (by simp))]
      map_smul' := fun c v => by
        have hf : f (c • v) = c • f v := funext fun z => real_inner_smul_right _ _ _
        exact hf ▸ gradientFun_const_smul g c ((hs v).mdifferentiableAt (by simp)) }
  have hn (v : F) : ‖T v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, hEnorm.inner_eq]
    exact (euclideanFactor_coordinate_smooth_norm g hEnorm hRic e y v).2 x
  refine ⟨⟨T, hn⟩, fun _ => rfl, ?_⟩
  intro v hv a b
  obtain ⟨_, hess⟩ := euclideanFactor_unit_coordinate g hEnorm hRic e y hv
  have hp (z : M) (u : TangentSpace I z) :
      (LeviCivita g).toFun (fun w => gradFun g (f v) w) z u = 0 := by
    let w := (LeviCivita g).toFun (fun q => gradFun g (f v) q) z u
    have he : g.inner z w w = 0 := by
      rw [← hessFun_eq_cov_grad g (hs v) z u w, (hess z).1]
      rfl
    by_contra hne
    exact (g.pos z w hne).ne' he
  exact riemannOp_apply_eq_zero_of_covApply_eq_smul (LeviCivita g) (LeviCivita_torsion_eq_zero g)
    (Z := fun z => gradFun g (f v) z) (gradFun_contMDiff_total_section g (hs v)) (c := 0)
    (fun z q => by rw [hp, zero_smul]) x a b

end DifferentialGeometry

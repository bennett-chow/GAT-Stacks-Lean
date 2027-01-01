/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InvariantConnection
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Sections

/-!
# Curvature of the actual left-invariant Riemannian metric

The geometric curvature operator is the transported algebraic Koszul curvature.
Consequently a bracket bound gives a quadratic curvature bound in the metric's
own fiber norms, without identifying them with the manifold model-space norm.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The actual geometric curvature of invariant fields is the algebraic Koszul
curvature, with convention `R(X,Y)Z = ∇X∇Y Z - ∇Y∇X Z - ∇[X,Y] Z`. -/
theorem riemannOp_mulInvariantVectorField
    (c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G))
    (x y z : GroupLieAlgebra I G) (g : G) :
    riemannOp (leviCivitaConnectionOfMetric (leftInvariantMetric c)) g
      (mulInvariantVectorField x g) (mulInvariantVectorField y g)
      (mulInvariantVectorField z g) =
    mulInvariantVectorField (LieAlgebra.koszulCurvature (c := c) x y z) g := by
  rw [riemannOp_apply_smooth _
    (contMDiff_mulInvariantVectorField_smooth x)
    (contMDiff_mulInvariantVectorField_smooth y)
    (contMDiff_mulInvariantVectorField_smooth z), riemannSec_def]
  have hK (u v : GroupLieAlgebra I G) :
      covApply (leviCivitaConnectionOfMetric (leftInvariantMetric c))
        (mulInvariantVectorField u) (mulInvariantVectorField v) =
      mulInvariantVectorField (LieAlgebra.koszulProduct (c := c) u v) :=
    funext (leviCivita_mulInvariantVectorField c u v)
  have hb : VectorField.mlieBracket I (mulInvariantVectorField x)
      (mulInvariantVectorField y) = mulInvariantVectorField ⁅x, y⁆ :=
    (mulInvariantVector_mlieBracket x y).symm
  rw [hK, hK, hb]
  simp only [leviCivita_mulInvariantVectorField]
  change _ = leftTranslateTangentEquiv g (LieAlgebra.koszulCurvature (c := c) x y z)
  simp only [LieAlgebra.koszulCurvature, map_sub, leftTranslateTangentEquiv_apply]

/-- A bound on the actual tangent Lie bracket gives a quadratic bound on the
geometric curvature. Every norm is explicitly the metric norm, so the statement
does not require the model-space norm to coincide with the chosen metric. -/
theorem sqrt_inner_riemannOp_le
    (c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hbracket : ∀ x y : GroupLieAlgebra I G,
      Real.sqrt (c.inner ⁅x, y⁆ ⁅x, y⁆) ≤
        κ * Real.sqrt (c.inner x x) * Real.sqrt (c.inner y y))
    (g : G) (v w u : TangentSpace I g) :
    let metric := leftInvariantMetric c
    let R := riemannOp (leviCivitaConnectionOfMetric metric) g v w u
    Real.sqrt (metric.inner g R R) ≤
      (6 * κ ^ 2) * Real.sqrt (metric.inner g v v) *
        Real.sqrt (metric.inner g w w) * Real.sqrt (metric.inner g u u) := by
  obtain ⟨x, rfl⟩ := (leftTranslateTangentEquiv (I := I) g).surjective v
  obtain ⟨y, rfl⟩ := (leftTranslateTangentEquiv (I := I) g).surjective w
  obtain ⟨z, rfl⟩ := (leftTranslateTangentEquiv (I := I) g).surjective u
  dsimp only
  simp only [leftTranslateTangentEquiv_apply, riemannOp_mulInvariantVectorField,
    leftInvariantMetric_inner_mulInvariantVectorField]
  exact LieAlgebra.norm_koszulCurvature_le (c := c) hκ hbracket x y z

end LieGroup

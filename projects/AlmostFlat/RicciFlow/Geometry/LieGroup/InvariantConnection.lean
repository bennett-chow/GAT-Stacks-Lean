/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InvariantMetric
import RicciFlow.Algebra.Lie.Koszul
import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Formula
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

/-!
# The Levi-Civita derivative of left-invariant fields

For the actual metric constructed from a positive core at the identity, the
existing geometric Levi-Civita connection is the algebraic Koszul product on
invariant fields. The Lie bracket is Mathlib's actual tangent Lie bracket.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The constructed metric's actual Levi-Civita connection is smooth, including
in dimension zero and without a countability hypothesis on the group. -/
instance leftInvariantConnection_isContMDiff
    (c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G)) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnectionOfMetric (leftInvariantMetric c)) ∞ :=
  leviCivitaConnectionOfMetric_contMDiffCovariantDerivative _

/-- The geometric Levi-Civita derivative of invariant fields is the invariant
field of their algebraic Koszul product. -/
theorem leviCivita_mulInvariantVectorField
    (c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G))
    (x y : GroupLieAlgebra I G) (g : G) :
    leviCivitaConnectionOfMetric (leftInvariantMetric c)
      (mulInvariantVectorField y) g (mulInvariantVectorField x g) =
    mulInvariantVectorField (LieAlgebra.koszulProduct (c := c) x y) g := by
  apply DifferentialGeometry.Geometry.Connection.SmoothRiemannianMetric.eq_of_inner_eq
    (leftInvariantMetric c)
  intro z
  obtain ⟨z₀, rfl⟩ := (leftTranslateTangentEquiv (I := I) g).surjective z
  rw [leftTranslateTangentEquiv_apply]
  have hX := (contMDiff_mulInvariantVectorField_smooth (I := I) x).mdifferentiableAt
    (x := g) (by simp)
  have hY := (contMDiff_mulInvariantVectorField_smooth (I := I) y).mdifferentiableAt
    (x := g) (by simp)
  have hZ := (contMDiff_mulInvariantVectorField_smooth (I := I) z₀).mdifferentiableAt
    (x := g) (by simp)
  have hF := leviCivitaConnectionOfMetric_inner_eq_koszulScalar
    (leftInvariantMetric c) (mulInvariantVectorField x) (mulInvariantVectorField y)
    (mulInvariantVectorField z₀) g hX hY hZ
  have hb (u v : GroupLieAlgebra I G) :
      VectorField.mlieBracket I (mulInvariantVectorField u) (mulInvariantVectorField v) =
        mulInvariantVectorField ⁅u, v⁆ := (mulInvariantVector_mlieBracket u v).symm
  simp only [koszulScalar, hb, leftInvariantMetric_inner_mulInvariantVectorField,
    directionalDerivAlong, mvfderiv_const, zero_apply,
    zero_add, zero_sub] at hF
  rw [hF, leftInvariantMetric_inner_mulInvariantVectorField]
  have hK := LieAlgebra.two_inner_koszulProduct (c := c) x y z₀
  change 2 * c.inner (LieAlgebra.koszulProduct (c := c) x y) z₀ =
    c.inner ⁅x, y⁆ z₀ - c.inner ⁅y, z₀⁆ x + c.inner ⁅z₀, x⁆ y at hK
  have hs (u v : GroupLieAlgebra I G) : c.inner u v = c.inner v u := by
    simpa using c.conj_inner_symm v u
  rw [hs x ⁅y, z₀⁆, hs y ⁅z₀, x⁆, hs z₀ ⁅x, y⁆]
  linarith

end LieGroup

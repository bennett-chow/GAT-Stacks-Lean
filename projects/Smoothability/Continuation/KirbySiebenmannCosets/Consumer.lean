import Continuation.KirbySiebenmannCosets.All
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-! A strictly nonidentity vertex has the same actual connected component as the identity. -/
noncomputable section
open Smoothability.TopologicalHomeomorphismFamily CategoryTheory Convexity SSet
open scoped Simplicial

private def edgeCoefficient : C(SimplexCategory.toTop₀.obj ⦋1⦌, ℝ) :=
  ⟨fun t => t.weights 1, StdSimplex.continuous_weights_apply ℝ _⟩

private theorem coefficient_face (i : Fin 2) (t : SimplexCategory.toTop₀.obj ⦋0⦌) :
    edgeCoefficient (SimplexCategory.toTop₀.map (SimplexCategory.δ i) t) =
      if (SimplexCategory.δ i).toOrderHom 0 = 1 then 1 else 0 := by
  obtain rfl : t = StdSimplex.single 0 := Subsingleton.elim _ _
  change (StdSimplex.map (SimplexCategory.δ i).toOrderHom (StdSimplex.single 0)).weights 1 = _
  simp [StdSimplex.map_single, Finsupp.single_apply]

example : ∃ q : (topPLCosetSSet (ℝ × ℝ)) _⦋0⦌, q ≠ topPLIdentityVertex (ℝ × ℝ) ∧
    SSet.π₀.mk q = SSet.π₀.mk (topPLIdentityVertex (ℝ × ℝ)) := by
  let F := ℝ × ℝ
  let P := SimplexCategory.toTop₀.obj ⦋0⦌
  let Y := topPLCosetSSet F
  let q : Y _⦋0⦌ := (topPLProjection F).app _ (quadraticShearFamily (ContinuousMap.const P 1))
  refine ⟨q, quadraticShear_nonidentity_vertex, Eq.symm (SSet.π₀.sound ?_)⟩
  let a := quadraticShearFamily edgeCoefficient
  let t : (simplicialSet F) _⦋1⦌ := a
  let v : (simplicialSet F) _⦋0⦌ :=
    (1 : Smoothability.TopologicalHomeomorphismFamily P F)
  let w : (simplicialSet F) _⦋0⦌ := quadraticShearFamily (ContinuousMap.const P 1)
  suffices e : (simplicialSet F).Edge v w from e.map (topPLProjection F)
  refine SSet.Edge.mk t ?_ ?_
  · apply Smoothability.TopologicalHomeomorphismFamily.ext
    rintro ⟨s, x, y⟩
    change (s, x, y + edgeCoefficient
      (SimplexCategory.toTop₀.map (SimplexCategory.δ 1) s) * x ^ 2) = (s, x, y)
    rw [coefficient_face, ite_eq_right (by decide), zero_mul, add_zero]
  · apply Smoothability.TopologicalHomeomorphismFamily.ext
    rintro ⟨s, x, y⟩
    change (s, x, y + edgeCoefficient
      (SimplexCategory.toTop₀.map (SimplexCategory.δ 0) s) * x ^ 2) = (s, x, y + 1 * x ^ 2)
    rw [coefficient_face, ite_eq_left (by decide)]

import IndexTheory.Index.SmoothDPlus4
import DifferentialGeometry.Tensor.Exterior.Leibniz
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualExteriorSquarePrimitive4
open DifferentialGeometry DifferentialForm SmoothDPlus4 Spin4.VariationWeitzenbock4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem reindex_four_cycle (θ : DifferentialForm I M 4) :
    reindex (Fin.finAddFlipAssoc (m := 1) (p := 1) (n := 2)) θ = θ := by
  ext x v
  change (θ x).toAlternatingMap (v ∘ Fin.finAddFlipAssoc (m := 1) (p := 1) (n := 2)) = _
  rw [AlternatingMap.map_perm]
  have hs : Equiv.Perm.sign (Fin.finAddFlipAssoc (m := 1) (p := 1) (n := 2)) = 1 := by decide
  rw [hs]
  simp

/-- The pinned exterior derivative and factorial-normalized wedge give an
actual primitive for the exterior square of a smooth exact two-form. -/
theorem exterior_square_exact [BoundarylessManifold I M] (β : DifferentialForm I M 1) :
    exteriorDerivative (wedge β (exteriorDerivative β)) =
      wedge (exteriorDerivative β) (exteriorDerivative β) := by
  have h := exteriorDerivative_wedge β (exteriorDerivative β)
  have he : finCongr (Nat.add_assoc 1 2 1) = Equiv.refl (Fin 4) := by ext j; rfl
  rw [he,reindex_refl,reindex_four_cycle,exteriorDerivative_sq] at h
  have hz : wedge β (0 : DifferentialForm I M 3) = 0 := by
    have hh := wedge_smul (0 : ℝ) β (0 : DifferentialForm I M 3)
    simpa only [zero_smul] using hh
  simpa only [hz,smul_zero,add_zero] using h

/-- The genuine smooth three-form α∧dα, built from the original real covector. -/
def exactExteriorPrimitive [BoundarylessManifold I M]
    (α : SmoothRealOneForm (I := I) (M := M)) : DifferentialForm I M 3 :=
  wedge (ofCotangent (fun x => α x) α.contMDiff) (realExterior α)

/-- The actual primitive differentiates to the original real exterior square. -/
theorem exactExteriorPrimitive_derivative [BoundarylessManifold I M]
    (α : SmoothRealOneForm (I := I) (M := M)) :
    exteriorDerivative (exactExteriorPrimitive α) = wedge (realExterior α) (realExterior α) :=
  exterior_square_exact (ofCotangent (fun x => α x) α.contMDiff)
end IndexTheory.Index.ActualExteriorSquarePrimitive4
#print axioms IndexTheory.Index.ActualExteriorSquarePrimitive4.exactExteriorPrimitive_derivative
#lint- only unusedArguments simpNF synTaut

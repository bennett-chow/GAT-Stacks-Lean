import DifferentialGeometry.Tensor.Exterior.Basic
import IndexTheory.Algebra.Normalization

/-!
# The rank-four angular combination on actual bundled differential forms

This module proves only the linear combination step TR04, conditional on the
two explicit numerator derivative identities TR03. The tautological numerators
and the sphere bundle are not supplied by this module. No CGB theorem is claimed.
-/

namespace IndexTheory

noncomputable section
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The prescribed coefficients applied to the actual smooth three-form numerators. -/
def combineAngularNumerators4 (phi0 phi1 : DifferentialForm I S 3) :
    DifferentialForm I S 3 :=
  (1 / (12 * Real.pi ^ 2)) • phi0 + (1 / (8 * Real.pi ^ 2)) • phi1

/-- Transgression's linear combination step; all differential identities are explicit. -/
theorem exteriorDerivative_combineAngularNumerators4 [BoundarylessManifold I S]
    (phi0 phi1 : DifferentialForm I S 3) (B F : DifferentialForm I S 4)
    (h0 : exteriorDerivative phi0 = (-(3 / 2 : ℝ)) • B)
    (h1 : exteriorDerivative phi1 = B - (1 / 4 : ℝ) • F) :
    exteriorDerivative (combineAngularNumerators4 phi0 phi1) =
      -((1 / (32 * Real.pi ^ 2)) • F) := by
  have hb : (1 / (12 * Real.pi ^ 2)) * (-(3 / 2 : ℝ)) +
      1 / (8 * Real.pi ^ 2) = 0 := by field_simp; ring
  have hf : (1 / (8 * Real.pi ^ 2)) * (1 / 4 : ℝ) =
      1 / (32 * Real.pi ^ 2) := by field_simp; ring
  rw [combineAngularNumerators4, exteriorDerivative_add,
    exteriorDerivative_smul, exteriorDerivative_smul, h0, h1,
    smul_sub, smul_smul, smul_smul, ← add_sub_assoc, ← add_smul,
    hb, zero_smul, zero_sub, hf]

end
end IndexTheory

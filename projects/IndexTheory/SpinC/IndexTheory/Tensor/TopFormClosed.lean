import DifferentialGeometry.Tensor.Exterior.Basic
import DifferentialGeometry.Bundle.TangentSpace

/-! # Forms above the manifold dimension vanish -/
noncomputable section
open Bundle Manifold Module
open scoped Manifold ContDiff
namespace DifferentialGeometry.DifferentialForm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An alternating form of degree greater than the model dimension vanishes. -/
theorem eq_zero_of_finrank_lt {k : ℕ} (α : DifferentialForm I M k)
    (hk : finrank ℝ E < k) : α = 0 := by
  ext x v
  apply (α x).toAlternatingMap.map_linearDependent
  intro hv
  have hc := hv.fintype_card_le_finrank
  have hd : finrank ℝ (TangentSpace I x) = finrank ℝ E :=
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq
  rw [Fintype.card_fin, hd] at hc
  omega

/-- Every smooth top-degree differential form is closed. -/
theorem exteriorDerivative_eq_zero_of_finrank [BoundarylessManifold I M] {k : ℕ}
    (α : DifferentialForm I M k) (hk : finrank ℝ E = k) :
    exteriorDerivative α = 0 :=
  eq_zero_of_finrank_lt _ (by omega)

end DifferentialGeometry.DifferentialForm

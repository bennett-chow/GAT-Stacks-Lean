import DifferentialGeometry.Topology.Manifold.Orientation
import DifferentialGeometry.Bundle.TangentSpace

/-! # The constant orientation of a model vector space -/
noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.ManifoldOrientation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

omit [FiniteDimensional ℝ E] in
private theorem tangentChartEquiv_model (p x : E)
    (hx : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).baseSet) :
    tangentChartEquiv 𝓘(ℝ,E) E p x hx = LinearEquiv.refl ℝ E := by
  ext v
  rw [tangentChartEquiv, Trivialization.linearEquivAt_apply,
    ← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hx,
    TangentBundle.continuousLinearMapAt_model_space]
  rfl

/-- A vector-space orientation as the constant orientation of its smooth manifold. -/
def modelSpace (o : Orientation ℝ E (Fin n)) (hdim : finrank ℝ E = n) :
    ManifoldOrientation 𝓘(ℝ,E) E n where
  dimension_eq := hdim
  orientation _ := o
  locally_constant p x hx := by
    let t := trivializationAt E (TangentSpace 𝓘(ℝ,E)) p
    refine ⟨t.baseSet, t.open_baseSet, hx, fun _ h => h, ?_⟩
    intro y hy
    rw [tangentChartEquiv_model, tangentChartEquiv_model]
    rfl

@[simp] theorem modelSpace_orientation (o : Orientation ℝ E (Fin n))
    (hdim : finrank ℝ E = n) (x : E) : (modelSpace o hdim).orientation x = o := rfl

end DifferentialGeometry.ManifoldOrientation

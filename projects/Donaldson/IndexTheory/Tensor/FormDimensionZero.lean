import IndexTheory.Tensor.TopFormClosed
import DifferentialGeometry.Tensor.Exterior.Cochain
import DifferentialGeometry.Tensor.Exterior.ZeroForm
import Mathlib.Topology.Compactness.Compact

/-! # The zero-dimensional and above-dimension endpoints for actual forms -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
include I in
/-- A manifold with zero-dimensional real model has discrete topology. -/
theorem discreteTopology_of_model_finrank_zero (hd : Module.finrank ℝ E = 0) :
    DiscreteTopology M := by
  let : Subsingleton E := (Module.finrank_zero_iff).mp hd
  let : Subsingleton H := I.injective.subsingleton
  let : DiscreteTopology H := inferInstance
  exact ChartedSpace.discreteTopology H M

omit [IsManifold I ∞ M] in
include I in
/-- Compact zero-dimensional manifolds have finitely many points, without any
connectedness assumption. -/
theorem finite_of_compact_model_finrank_zero [CompactSpace M]
    (hd : Module.finrank ℝ E = 0) : Finite M := by
  let : DiscreteTopology M := discreteTopology_of_model_finrank_zero (I := I) hd
  exact finite_of_compact_of_discrete

/-- Positive-degree forms vanish on a zero-dimensional manifold. -/
theorem differentialForm_eq_zero_of_model_finrank_zero {k : ℕ}
    (hd : Module.finrank ℝ E = 0) (hk : 0 < k) (α : DifferentialForm I M k) : α = 0 :=
  DifferentialForm.eq_zero_of_finrank_lt α (by omega)

/-- Every actual form is closed on a zero-dimensional manifold. -/
theorem exteriorDerivative_eq_zero_of_model_finrank_zero [BoundarylessManifold I M]
    (hd : Module.finrank ℝ E = 0) {k : ℕ} (α : DifferentialForm I M k) :
    DifferentialForm.exteriorDerivative α = 0 :=
  DifferentialForm.eq_zero_of_finrank_lt _ (by omega)

/-- On a discrete manifold every function is smooth, so actual zero-forms
identify with all real-valued functions, not just the constant functions. -/
def zeroFormFunctionEquivOfDiscrete [DiscreteTopology M] :
    DifferentialForm I M 0 ≃ₗ[ℝ] (M → ℝ) where
  toFun := DifferentialForm.toFunction
  invFun f := DifferentialForm.ofFunction f contMDiff_of_discreteTopology
  left_inv := DifferentialForm.ofFunction_toFunction
  right_inv f := DifferentialForm.toFunction_ofFunction f contMDiff_of_discreteTopology
  map_add' := DifferentialForm.toFunction_add
  map_smul' := DifferentialForm.toFunction_smul

/-- Every smooth form space on a compact zero-dimensional manifold is finite
dimensional. In degree zero this is the space of all functions on its finite
set of points; in positive degree it is the zero space. -/
theorem finiteDimensional_forms_of_model_finrank_zero [CompactSpace M]
    (hd : Module.finrank ℝ E = 0) (k : ℕ) :
    FiniteDimensional ℝ (DifferentialForm I M k) := by
  by_cases hk : k = 0
  · subst k
    let : DiscreteTopology M := discreteTopology_of_model_finrank_zero (I := I) hd
    let : Finite M := finite_of_compact_model_finrank_zero (I := I) hd
    let : Fintype M := Fintype.ofFinite M
    exact FiniteDimensional.of_injective
      (zeroFormFunctionEquivOfDiscrete (I := I) (M := M)).toLinearMap
      (zeroFormFunctionEquivOfDiscrete (I := I) (M := M)).injective
  · let : Subsingleton (DifferentialForm I M k) := ⟨fun α β => by
      rw [differentialForm_eq_zero_of_model_finrank_zero hd (Nat.pos_of_ne_zero hk) α,
        differentialForm_eq_zero_of_model_finrank_zero hd (Nat.pos_of_ne_zero hk) β]⟩
    infer_instance

end IndexTheory

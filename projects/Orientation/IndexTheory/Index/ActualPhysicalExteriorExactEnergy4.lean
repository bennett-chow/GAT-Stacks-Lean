import IndexTheory.Index.PhysicalExteriorWedgeEnergy4
import IndexTheory.Index.ActualExteriorSquarePrimitive4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualPhysicalExteriorExactEnergy4
open PhysicalExteriorWedgeEnergy4 ActualExteriorSquarePrimitive4
open MetricComplexTwoForm4 MetricTwoFormRange4
open DifferentialGeometry Bundle Set Filter
open Spin4 Spin4.WeakLocalization4 Spin4.VariationWeitzenbock4 SmoothDPlus4 FullExteriorFrame4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))


/-- The actual physical Hodge-star energy is a coefficient of the actual
exterior derivative of α∧dα. This is pointwise and makes no integral claim. -/
theorem physical_star_energy_eq_exact_primitive
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    (inner ℂ (fullExteriorValue C g q hm hq α x)
      (starOperator (fullExteriorValue C g q hm hq α x))).re =
      (DifferentialForm.exteriorDerivative (exactExteriorPrimitive α) x)
        (fun i => ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single i 1)) := by
  rw [exactExteriorPrimitive_derivative]
  exact fullExterior_star_energy_eq_wedge C g q hm hq α x
end IndexTheory.Index.ActualPhysicalExteriorExactEnergy4
#print axioms IndexTheory.Index.ActualPhysicalExteriorExactEnergy4.physical_star_energy_eq_exact_primitive
#lint- only unusedArguments simpNF synTaut

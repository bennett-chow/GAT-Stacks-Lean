import SpinCIndex.CanonicalDeterminant.IndexTheory.Donaldson.Assembly
import SpinCIndex.CanonicalDeterminant.IndexTheory.Donaldson.IntegralFiniteGeneration

/-!
# The integral-topology input is proved on the actual geometric carrier

The final target is unchanged. Actual singular-chain finite support, natural
integral evaluation, cap duality for the supplied fundamental class, and an
explicit cup-one calculation discharge the original integral-topology goal.
Gauge theory and Elkies remain open, explicit inputs.
-/
namespace IndexTheory.Donaldson
noncomputable section
open DifferentialGeometry.Topology

/-- The original topological input, proved with no extra hypothesis. -/
theorem integralTopologyGoal : IntegralTopologyGoal := by
  intro M _ _ _ _ _ _ u hu
  exact ⟨integralH2_free u hu, integralH2_finite u hu,
    intersectionForm_isSymm u, intersectionForm_isUnimodular u hu⟩

/-- The unchanged Donaldson target now reduces to the two remaining substantive
inputs: the geometric Seiberg–Witten bound and the arithmetic Elkies theorem. -/
theorem donaldsonGoal_of_SW_and_Elkies
    (hSW : SWBoundGoal) (hElkies : ElkiesStatement) : DonaldsonGoal :=
  donaldsonGoal_of_three_inputs integralTopologyGoal hSW hElkies

end
end IndexTheory.Donaldson

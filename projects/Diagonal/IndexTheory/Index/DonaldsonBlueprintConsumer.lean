import IndexTheory.Index.DonaldsonGeometricChoices
import IndexTheory.Donaldson.IntegralTopology
import IndexTheory.Donaldson.CharacteristicCoset
import IndexTheory.Donaldson.ElkiesAnalyticReduction
import IndexTheory.Donaldson.LatticePoissonTransform

/-!
# Actual-carrier consumers for the fourth blueprint iteration

These checks retain the original supplied fundamental class and target.
The characteristic-coset consumer is a proved topological/algebraic consequence.
The final assembly is explicitly CONDITIONAL on the entire remaining geometric
SW input. Neither theorem constructs spin-c structures or proves that input.
This module is downstream of Donaldson and stays outside the common aggregate.
-/

noncomputable section
open IndexTheory.Donaldson
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

namespace IndexTheory.Index

/-- Once the determinant of one genuine spin-c structure is proved
characteristic, the actual supplied pairing expresses every other characteristic
class as THAT determinant class plus twice an integral class. The anchor is not
replaced by an independently chosen characteristic vector. -/
theorem characteristic_twist_difference_for_intersectionForm
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Model4 M] [SimplyConnectedSpace M]
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    {c₀ c : IntegralH2 M} (hc₀ : IsCharacteristic (intersectionForm u) c₀)
    (hc : IsCharacteristic (intersectionForm u) c) :
    ∃ a : IntegralH2 M, c = c₀ + (2 : ℤ) • a := by
  let := integralH2_free u hu
  exact (isCharacteristic_iff_add_two_smul (intersectionForm u)
    (intersectionForm_isUnimodular u hu) hc₀ c).mp hc

/-- Exact conditional endpoint with internally chosen metric and supplied-class
orientation. The fixed model generator must separately be analytically
calibrated before supplying the geometric hypothesis h. Actual integral topology
and the actual Poisson-based Elkies producer are already discharged here. -/
theorem donaldsonGoal_of_calibrated_SW_input
    (c : integralLocalHomology 4 (0 : Model4))
    (hc : Function.Bijective (fun k : ℤ => k • c))
    (h : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace Model4 M] [IsManifold 𝓘(ℝ, Model4) ∞ M] [SimplyConnectedSpace M],
      ∀ (_g : SmoothRiemannianMetric 𝓘(ℝ, Model4) M)
        (o : SmoothOrientation 𝓘(ℝ, Model4) M),
        ∀ u : integralSingularHomology 4 M, IsFundamentalClass4 u →
          IsCalibratedFundamentalClass euclideanModelOrientation4 c o u →
          PositiveDefinite (-intersectionForm u) → SWIndexBound (intersectionForm u)) :
    DonaldsonGoal :=
  donaldsonGoal_of_SW_and_Elkies
    (swBoundGoal_of_calibratedGeometricChoices c hc h)
    (elkies_of_latticePoisson latticePoissonStatement)

end IndexTheory.Index

import IndexTheory.Donaldson.Targets
import SpinCIndex.CanonicalDeterminant.IndexTheory.Donaldson.Reduction

/-!
# Open geometric interfaces and a conditional assembly theorem

These `Goal` definitions expose, rather than supply, all missing mathematical
inputs. In particular, no instance below asserts that a geometric intersection
form is free, finite, symmetric or unimodular.
-/
namespace IndexTheory.Donaldson
noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry.Topology

/-- Topological obligations for the actual singular-cohomology pairing. -/
def IntegralTopologyGoal : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Model4 M] [IsManifold 𝓘(ℝ, Model4) ∞ M] [SimplyConnectedSpace M],
    ∀ u : integralSingularHomology 4 M, IsFundamentalClass4 u →
      Module.Free ℤ (IntegralH2 M) ∧ Module.Finite ℤ (IntegralH2 M) ∧
      (intersectionForm u).IsSymm ∧ IsUnimodular (intersectionForm u)

/-- The gauge-theoretic bound on the actual geometric pairing. -/
def SWBoundGoal : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Model4 M] [IsManifold 𝓘(ℝ, Model4) ∞ M] [SimplyConnectedSpace M],
    ∀ u : integralSingularHomology 4 M, IsFundamentalClass4 u →
      PositiveDefinite (-intersectionForm u) → SWIndexBound (intersectionForm u)

/-- Once the three named, still-open inputs are proved, the exact geometric
statement follows. This theorem does not discharge any of those inputs. -/
theorem donaldsonGoal_of_three_inputs
    (hTopology : IntegralTopologyGoal) (hSW : SWBoundGoal)
    (hElkies : ElkiesStatement) : DonaldsonGoal := by
  apply donaldsonGoal_of_negativeGoal
  intro M _ _ _ _ _ _ u hu hn
  obtain ⟨hfree, hfinite, hsymm, hperfect⟩ := hTopology M u hu
  let := hfree
  let := hfinite
  exact negative_standard_of_elkies_and_SWIndexBound hElkies
    (intersectionForm u) hsymm hperfect hn (hSW M u hu hn)

end
end IndexTheory.Donaldson

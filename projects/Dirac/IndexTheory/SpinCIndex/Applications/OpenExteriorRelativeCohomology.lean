import IndexTheory.SpinCIndex.Applications.PuncturedExteriorHomotopy
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeComparison
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainHomotopy

noncomputable section

namespace IndexTheory.SpinCIndex.OpenExteriorRelativeCohomology
open DifferentialGeometry.Topology PuncturedExteriorHomotopy

variable {E : Type*} [NormedAddCommGroup E]

/-- The actual identity map of the ambient space sends the open exterior to the puncture. -/
theorem exterior_mapsTo_puncture (R : ℝ) (hR : 0 ≤ R) :
    Set.MapsTo (ContinuousMap.id E) {x : E | R < ‖x‖} {x : E | x ≠ 0} := by
  intro x hx
  exact norm_pos_iff.mp (lt_of_le_of_lt hR hx)

variable [NormedSpace ℝ E]

/-- All integral cohomology degrees of the actual subspace inclusion are bijective. -/
theorem inclusion_cohomology_bijective (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    Function.Bijective (integralSingularCohomologyMap n (inclusion (E := E) R hR)) :=
  integralSingularCohomologyMap_bijective_of_homotopyEquiv
    (exteriorEquivPunctured R hR) n

/-- The actual contravariant pair map goes from the punctured pair cohomology
 to the open-exterior pair cohomology and is bijective in every degree. -/
theorem relative_cohomology_bijective (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    Function.Bijective (integralRelativeCohomologyMap n (ContinuousMap.id E)
      (exterior_mapsTo_puncture R hR)) := by
  apply integralRelativeCohomologyMap_bijective_of_absolute_and_subspace
  · intro k
    rw [integralSingularCohomologyMap_id]
    exact Function.bijective_id
  · intro k
    exact inclusion_cohomology_bijective R hR k

/-- The isomorphism retains the literal pair-map forward direction. -/
def relativeCohomologyEquiv (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    integralRelativeCohomology n {x : E | x ≠ 0} ≃ₗ[ℤ]
      integralRelativeCohomology n {x : E | R < ‖x‖} :=
  LinearEquiv.ofBijective
    (integralRelativeCohomologyMap n (ContinuousMap.id E) (exterior_mapsTo_puncture R hR))
    (relative_cohomology_bijective R hR n)

theorem relativeCohomologyEquiv_apply (R : ℝ) (hR : 0 ≤ R) (n : ℕ)
    (a : integralRelativeCohomology n {x : E | x ≠ 0}) :
    relativeCohomologyEquiv R hR n a =
      integralRelativeCohomologyMap n (ContinuousMap.id E)
        (exterior_mapsTo_puncture R hR) a := rfl

end IndexTheory.SpinCIndex.OpenExteriorRelativeCohomology

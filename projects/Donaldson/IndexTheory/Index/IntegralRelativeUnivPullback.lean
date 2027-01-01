import IndexTheory.Index.IntegralRelativeRegionCohomology
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralRelativeUnivPullback
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open IntegralRelativeMayerVietoris IntegralRelativeSubsetTransport OrbitLineContractibleChart
open ComplexLocalThomClass
variable {X : Type} [TopologicalSpace X]

/-- Actual pullback from the full original pair to its universal region. -/
def pullback (n : ℕ) (S : Set X) : integralRelativeCohomology n S →ₗ[ℤ]
    integralRelativeCohomology n (onSubspace (univ : Set X) S) :=
  integralRelativeCohomologyMap n (toContinuousMap (univHomeomorph (X := X)))
    (show MapsTo (toContinuousMap (univHomeomorph (X := X))) (onSubspace univ S) S
      from fun _ h => h)

theorem pullback_bijective (n : ℕ) (S : Set X) : Function.Bijective (pullback n S) :=
  pairHomeomorph_bijective (univHomeomorph (X := X)) (onSubspace univ S) S
    (fun _ h => h) (fun _ h => h) n

/-- Original full-pair restriction to a genuine region. -/
def globalRestriction (n : ℕ) (S U : Set X) :
    integralRelativeCohomology n S →ₗ[ℤ] integralRelativeCohomology n (onSubspace U S) :=
  integralRelativeCohomologyMap n (singularSubspaceInclusion U)
    (show MapsTo (singularSubspaceInclusion U) (onSubspace U S) S from fun _ h => h)

/-- The universal-region comparison preserves the original restriction map. -/
theorem restriction_univ (n : ℕ) (S U : Set X) :
    (IntegralRelativeRegionCohomology.restriction n S univ U (subset_univ U)).comp
      (pullback n S) = globalRestriction n S U := by
  rw [IntegralRelativeRegionCohomology.restriction,pullback,← integralRelativeCohomologyMap_comp]
  rfl

end IndexTheory.Index.IntegralRelativeUnivPullback
#lint- only unusedArguments simpNF checkType synTaut

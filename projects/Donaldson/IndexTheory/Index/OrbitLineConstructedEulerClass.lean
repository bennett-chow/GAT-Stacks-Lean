import IndexTheory.Index.OrbitLineGlobalThomChartIndependence
import IndexTheory.Index.OrbitLineEulerPullback
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineConstructedEulerClass
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine DifferentialGeometry.Topology
open OrbitLineGlobalClassGluing OrbitLineGlobalThomConstruction
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  [CompactSpace (QuotientBase (X := X))]

/-- The actual integral zero-section class of the now CONSTRUCTED normalized
global Thom class. Tensor/dual Chern laws and sign calibration remain separate. -/
def eulerClass (n : ℤ) : integralSingularCohomology 2 (QuotientBase (X := X)) :=
  OrbitLineEulerPullback.eulerMap n (thomClass n)

/-- Uniqueness of the class constructed from the actual chart restrictions. -/
theorem thomClass_eq_of_chart_restrictions (n : ℤ)
    (τ : integralRelativeCohomology 2 (OrbitLineSmallPair.puncturedTotal (X := X) n))
    (hchart : ∀ q : QuotientBase (X := X),
      globalRestriction 2 n (trivializationAt Circle (Fiber (X := X)) q).baseSet τ =
        OrbitLineLocalThom.localClass n (trivializationAt Circle (Fiber (X := X)) q)) :
    τ = thomClass n := by
  let e := fun q : QuotientBase (X := X) => trivializationAt Circle (Fiber (X := X)) q
  have hc : (univ : Set (QuotientBase (X := X))) ⊆ ⋃ q, (e q).baseSet := by
    intro q _
    exact mem_iUnion.mpr ⟨q,FiberBundle.mem_baseSet_trivializationAt Circle (Fiber (X := X)) q⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun q => (e q).baseSet)
    (fun q => (e q).open_baseSet) hc
  have hn := OrbitLineCompatibleChartThom.normalized_of_chart_restrictions n e t
    (Subset.antisymm (subset_univ _) ht) τ hchart
  exact (Classical.choose_spec (compact_existsUnique (X := X) n)).2 τ ⟨hn,hchart⟩

/-- The newly assembled weight-zero class is EXACTLY the prior explicit
global zero-character class, by original chart restrictions. -/
theorem thomClass_zero : thomClass (X := X) 0 = OrbitLineZeroThom.thomClass := by
  symm
  apply thomClass_eq_of_chart_restrictions 0
  intro q
  exact OrbitLineZeroThom.thomClass_restrict_chart
    (trivializationAt Circle (Fiber (X := X)) q)

/-- The constructed zero-character integral class vanishes in the original
integral H2 of the actual quotient, without an assumed Chern identity. -/
theorem eulerClass_zero : eulerClass (X := X) 0 = 0 := by
  unfold eulerClass
  rw [thomClass_zero]
  exact OrbitLineEulerPullback.eulerMap_zeroThom

/-- Every actual fiber has its original cap-normalized generator. In
particular the constructed global class is nonzero when a base point exists. -/
theorem thomClass_ne_zero (n : ℤ) (q : QuotientBase (X := X)) :
    thomClass (X := X) n ≠ 0 := by
  intro hz
  have h := thomClass_normalized (X := X) n q
  rw [hz,map_zero] at h
  exact OrbitLineFiberThom.fiberClass_ne_zero n q h.symm

end IndexTheory.Index.OrbitLineConstructedEulerClass
#lint- only unusedArguments simpNF checkType synTaut

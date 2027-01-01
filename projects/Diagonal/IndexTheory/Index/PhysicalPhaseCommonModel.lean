import IndexTheory.Index.RealHyperplaneModel

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.PhysicalPhaseCommonModel
open RegularPhaseSlice CirclePhaseSlice
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- A nonzero complex functional gives a genuine nonzero real physical phase
functional on the original connection-spinor product. -/
theorem phase_ne_zero (l : E →L[ℂ] ℂ) (hl : l≠0) :
    phaseFunctional (A := P) l≠0 := by
  obtain ⟨v,hv⟩ : ∃ v, l v≠0 := by
    by_contra! h
    exact hl (ContinuousLinearMap.ext h)
  intro hz
  have h := congrArg (fun L : (P × E) →L[ℝ] ℝ => L (0,normalVector l v)) hz
  change imaginaryFunctional l (normalVector l v)=0 at h
  rw [imaginaryFunctional_normalVector l hv] at h
  exact one_ne_zero h

/-- One fixed original phase hyperplane is a common Banach model for every
functional chart. The equivalence is explicitly bounded in inherited norms;
no artificial complex structure, finite dimension or chosen index is used. -/
def coordinates (l l₀ : E →L[ℂ] ℂ) (hl : l≠0) (hl₀ : l₀≠0) :
    (phaseFunctional (A := P) l).ker ≃L[ℝ] (phaseFunctional (A := P) l₀).ker :=
  RealHyperplaneModel.modelEquiv (phaseFunctional (A := P) l) (phaseFunctional (A := P) l₀)
    (phase_ne_zero (P := P) l hl) (phase_ne_zero (P := P) l₀ hl₀)

end IndexTheory.Index.PhysicalPhaseCommonModel
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.PhysicalPhaseCommonModel.phase_ne_zero
#print axioms IndexTheory.Index.PhysicalPhaseCommonModel.phase_ne_zero
#check @IndexTheory.Index.PhysicalPhaseCommonModel.coordinates
#print axioms IndexTheory.Index.PhysicalPhaseCommonModel.coordinates
#lint- only unusedArguments simpNF synTaut

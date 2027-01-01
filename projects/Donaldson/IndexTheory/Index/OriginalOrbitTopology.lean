import IndexTheory.Index.SameRetainedOriginalImage
import IndexTheory.Index.RetainedHalfspaceModel
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OriginalOrbitTopology
open Set
open RecenterSolutionQuotient
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedAddCommGroup Z]

omit [NormedAddCommGroup Z] in
/-- The actual original SW solution orbit quotient is Hausdorff: the compact
Circle action is proper on the original Hausdorff subtype. No separation
property of an invented quotient topology is assumed. -/
theorem original_quotient_t2 (G : P × E → F) (f1 : P × E → Z) (u : E) (η : Z)
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η}) :
    let act := originalSolutionAction G f1 u η hs
    T2Space (UniversalCircleQuotient4.orbitQuotient act) := by
  let act := originalSolutionAction G f1 u η hs
  let := act
  let : ContinuousSMul Circle {x : P × E // G x=0 ∧ f1 x=η} :=
    RetainedPhysicalQuotient.continuous_actual_action _ u act (fun _ _ => rfl)
  let : ProperSMul Circle {x : P × E // G x=0 ∧ f1 x=η} := by
    constructor
    exact isProperMap_of_comp_of_t2 (continuous_smul.prodMk continuous_snd)
      continuous_snd isProperMap_snd_of_compactSpace
  infer_instance

/-- Compactness and the actual finite halfspace atlas give second countability
on its existing topology. No separability assumption on ambient H4 is needed. -/
theorem secondCountable_of_compact_halfspace_atlas {X : Type*} [TopologicalSpace X]
    (n : ℕ) (cs : ChartedSpace (FixedBoundaryModel.Halfspace (EuclideanSpace ℝ (Fin n))) X)
    (hc : CompactSpace X) : SecondCountableTopology X := by
  let := cs
  let := hc
  exact ChartedSpace.secondCountable_of_sigmaCompact
    (H:=FixedBoundaryModel.Halfspace (EuclideanSpace ℝ (Fin n))) X
end IndexTheory.Index.OriginalOrbitTopology
#lint- only unusedArguments simpNF synTaut

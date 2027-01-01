import IndexTheory.Index.MixedRetainedCompatibility
import IndexTheory.Index.FixedBoundaryModel

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.FixedMixedCompatibility
open Set Topology
open scoped ContDiff
open FixedBoundaryModel
variable {X Y X' Y' Q : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [TopologicalSpace Q]

/-- Fixed-model transport of the whole mixed quotient overlap. The boundary
CLE changes only the actual tangential coordinate, keeping signed radius;
the interior CLE is explicit, and no kernel dimension is silently assumed. -/
theorem transport_extensions (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (qC : OpenPartialHomeomorph Q (Halfspace X))
    (qI : OpenPartialHomeomorph Q Y)
    (t : OpenPartialHomeomorph (X × ℝ) Y)
    (hs : ContDiffOn ℝ ∞ t t.source) (hsi : ContDiffOn ℝ ∞ t.symm t.target)
    (hsource : (qC.symm.trans qI).source=Subtype.val ⁻¹' t.source)
    (htarget : (qI.symm.trans qC).source=t.target)
    (hforward : ∀ p ∈ (qC.symm.trans qI).source, (qC.symm.trans qI) p=t p.val)
    (hinverse : ∀ v ∈ (qI.symm.trans qC).source, ((qI.symm.trans qC) v).val=t.symm v) :
    let qC' := transportChart c qC
    let qI' := qI.transHomeomorph d.toHomeomorph
    let t' := FixedFiniteDimensionalModel.conjugate (ambientCoordinates c) d t
    ContDiffOn ℝ ∞ t' t'.source ∧ ContDiffOn ℝ ∞ t'.symm t'.target ∧
      (qC'.symm.trans qI').source=Subtype.val ⁻¹' t'.source ∧
      (qI'.symm.trans qC').source=t'.target ∧
      (∀ p ∈ (qC'.symm.trans qI').source, (qC'.symm.trans qI') p=t' p.val) ∧
      ∀ v ∈ (qI'.symm.trans qC').source, ((qI'.symm.trans qC') v).val=t'.symm v := by
  dsimp only
  have hsm := FixedFiniteDimensionalModel.conjugate_smooth (ambientCoordinates c) d t hs hsi
  refine ⟨hsm.1,hsm.2,?_,?_,?_,?_⟩
  · ext p
    change ((halfspaceCoordinates c).symm p ∈ (qC.symm.trans qI).source) ↔ _
    rw [hsource]
    rfl
  · ext v
    change (d.symm v ∈ (qI.symm.trans qC).source) ↔ _
    rw [htarget]
    rfl
  · intro p hp
    have ho : (halfspaceCoordinates c).symm p ∈ (qC.symm.trans qI).source := hp
    exact congrArg d (hforward _ ho)
  · intro v hv
    have ho : d.symm v ∈ (qI.symm.trans qC).source := hv
    exact congrArg (ambientCoordinates c) (hinverse _ ho)

end IndexTheory.Index.FixedMixedCompatibility
#lint- only unusedArguments simpNF synTaut

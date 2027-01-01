import IndexTheory.Index.RetainedBoundaryCompatibility
import IndexTheory.Index.FixedBoundaryModel

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.FixedBoundaryCompatibility
open Set Topology
open scoped ContDiff
open FixedBoundaryModel
variable {X Y X' Y' Q : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [TopologicalSpace Q]

/-- Transport exact smooth ambient extensions of complete quotient halfspace
chart overlaps to fixed tangential models. The same signed-radius coordinate
and the complete original quotient overlap are preserved. -/
theorem transport_extensions (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (qC : OpenPartialHomeomorph Q (Halfspace X))
    (qD : OpenPartialHomeomorph Q (Halfspace Y))
    (t : OpenPartialHomeomorph (X × ℝ) (Y × ℝ))
    (hs : ContDiffOn ℝ ∞ t t.source) (hsi : ContDiffOn ℝ ∞ t.symm t.target)
    (hsource : (qC.symm.trans qD).source=Subtype.val ⁻¹' t.source)
    (hforward : ∀ p ∈ (qC.symm.trans qD).source, ((qC.symm.trans qD) p).val=t p.val)
    (hinverse : ∀ q ∈ (qD.symm.trans qC).source, ((qD.symm.trans qC) q).val=t.symm q.val)
    (hrad : ∀ p, (t p).2=p.2) (hradi : ∀ q, (t.symm q).2=q.2) :
    let qC' := transportChart c qC
    let qD' := transportChart d qD
    let t' := FixedFiniteDimensionalModel.conjugate (ambientCoordinates c) (ambientCoordinates d) t
    ContDiffOn ℝ ∞ t' t'.source ∧ ContDiffOn ℝ ∞ t'.symm t'.target ∧
      (qC'.symm.trans qD').source=Subtype.val ⁻¹' t'.source ∧
      (∀ p ∈ (qC'.symm.trans qD').source, ((qC'.symm.trans qD') p).val=t' p.val) ∧
      (∀ q ∈ (qD'.symm.trans qC').source, ((qD'.symm.trans qC') q).val=t'.symm q.val) ∧
      (∀ p, (t' p).2=p.2) ∧ (∀ q, (t'.symm q).2=q.2) := by
  dsimp only
  have hsm := FixedBoundaryModel.conjugate_smooth c d t hs hsi
  refine ⟨hsm.1,hsm.2,?_,?_,?_,fun p => hrad _,fun q => hradi _⟩
  · ext p
    change ((halfspaceCoordinates c).symm p ∈ (qC.symm.trans qD).source) ↔ _
    rw [hsource]
    rfl
  · intro p hp
    have ho : (halfspaceCoordinates c).symm p ∈ (qC.symm.trans qD).source := hp
    exact congrArg (ambientCoordinates d) (hforward _ ho)
  · intro q hq
    have ho : (halfspaceCoordinates d).symm q ∈ (qD.symm.trans qC).source := hq
    exact congrArg (ambientCoordinates c) (hinverse _ ho)

end IndexTheory.Index.FixedBoundaryCompatibility
#lint- only unusedArguments simpNF synTaut

import IndexTheory.Index.PhysicalPhaseNormalization
import IndexTheory.Index.PhysicalOpenPhaseDomain
import IndexTheory.Index.OrbitPrincipalFiber

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.PhysicalOpenPhaseChange
open Set Topology RegularPhaseSlice CirclePhaseSlice PhysicalOpenPhaseDomain OrbitPrincipalFiber
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The genuine circle phase restores exactly the original configuration after
normalizing its physical spinor; this is a whole point equality. -/
theorem restore_original (u : E) (l m : E →L[ℂ] ℂ) (hm : m≠0)
    (x : (phaseFunctional (A := P) l).ker) (hx : m x.val.2≠0) :
    UniversalCircle4.shiftCircle u (phase ⟨m x.val.2,hx⟩)
      (realization u m (PhysicalPhaseNormalization.normalize m hm x.val))=
      realization u l x := by
  apply Prod.ext
  · change (PhysicalPhaseNormalization.normalize m hm x.val).val.1=x.val.1
    rw [PhysicalPhaseNormalization.normalize_original]
  · change ((phase ⟨m x.val.2,hx⟩ : Circle):ℂ) •
      (u+((PhysicalPhaseNormalization.normalize m hm x.val).val.2-u))-u=x.val.2-u
    rw [PhysicalPhaseNormalization.normalize_original]
    have he : u+(normalizeScalar m x.val.2-u)=normalizeScalar m x.val.2 := by abel
    rw [he]
    exact congrArg (fun v => v-u) (phase_smul_normalizeScalar m hx)

/-- Actual phase normalization maps the complete original overlap into the
target positive slice domain, using proved physical invariance of the subset. -/
theorem normalize_mem_domain (S : Set (P × E)) (u : E)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    (l m : E →L[ℂ] ℂ) (hm : m≠0) (x : domain S u l) (hx : m x.val.val.2≠0) :
    PhysicalPhaseNormalization.normalize m hm x.val.val ∈ domain S u m := by
  refine ⟨?_,?_⟩
  · apply (hS (phase ⟨m x.val.val.2,hx⟩) _).mp
    rw [restore_original u l m hm x.val hx]
    exact x.property.1
  · rw [PhysicalPhaseNormalization.normalize_original]
    change 0<(m (normalizeScalar m x.val.val.2)).re
    rw [functional_normalizeScalar m hx]
    exact norm_pos_iff.mpr hx

/-- The chart change stays on the SAME original quotient point. -/
theorem normalize_projection (S : Set (P × E)) (u : E)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    [MulAction Circle S]
    (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
    (l m : E →L[ℂ] ℂ) (hm : m≠0) (x : domain S u l) (hx : m x.val.val.2≠0) :
    projection (X := S) ⟨realization u m (PhysicalPhaseNormalization.normalize m hm x.val.val),
      (normalize_mem_domain S u hS l m hm x hx).1⟩=
      projection (X := S) ⟨realization u l x.val,x.property.1⟩ := by
  let y : S := ⟨realization u m (PhysicalPhaseNormalization.normalize m hm x.val.val),
    (normalize_mem_domain S u hS l m hm x hx).1⟩
  let z := phase ⟨m x.val.val.2,hx⟩
  have he : z • y=⟨realization u l x.val,x.property.1⟩ := by
    apply Subtype.ext
    rw [ha]
    exact restore_original u l m hm x.val hx
  change projection y=_
  rw [← he,projection_smul]

end IndexTheory.Index.PhysicalOpenPhaseChange
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.PhysicalOpenPhaseChange.normalize_projection
#print axioms IndexTheory.Index.PhysicalOpenPhaseChange.normalize_projection
#lint- only unusedArguments simpNF synTaut

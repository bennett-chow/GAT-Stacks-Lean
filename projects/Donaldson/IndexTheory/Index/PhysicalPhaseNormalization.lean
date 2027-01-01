import IndexTheory.Index.PhysicalPhaseCommonModel

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.PhysicalPhaseNormalization
open Set Topology RegularPhaseSlice CirclePhaseSlice
open scoped ContDiff
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

private def transverse (m : E →L[ℂ] ℂ) (hm : m≠0) : P × E :=
  Classical.choose (RealHyperplaneModel.exists_common_transverse
    (phaseFunctional (A := P) m) (phaseFunctional (A := P) m)
    (PhysicalPhaseCommonModel.phase_ne_zero (P := P) m hm) (PhysicalPhaseCommonModel.phase_ne_zero (P := P) m hm))

private theorem transverse_ne (m : E →L[ℂ] ℂ) (hm : m≠0) :
    phaseFunctional (A := P) m (transverse m hm)≠0 :=
  (Classical.choose_spec (RealHyperplaneModel.exists_common_transverse
    (phaseFunctional (A := P) m) (phaseFunctional (A := P) m)
    (PhysicalPhaseCommonModel.phase_ne_zero (P := P) m hm) (PhysicalPhaseCommonModel.phase_ne_zero (P := P) m hm))).1

/-- A bounded retraction to the actual phase hyperplane, used only to give
the literal normalization its correct normed codomain. -/
def projection (m : E →L[ℂ] ℂ) (hm : m≠0) :
    (P × E) →L[ℝ] (phaseFunctional (A := P) m).ker :=
  let w : P × E := transverse (P := P) m hm
  let B : (P × E) →L[ℝ] (P × E) :=
    OrbitPhaseKernelEquiv.phaseProjection (phaseFunctional (A := P) m) w
  B.codRestrict (phaseFunctional (A := P) m).ker
    (fun x => OrbitPhaseKernelEquiv.phaseProjection_phase
      (phaseFunctional (A := P) m) w x (transverse_ne (P := P) m hm))

theorem projection_fix (m : E →L[ℂ] ℂ) (hm : m≠0) (x : P × E)
    (hx : phaseFunctional m x=0) : (projection m hm x).val=x := by
  change OrbitPhaseKernelEquiv.phaseProjection _ _ x=x
  rw [OrbitPhaseKernelEquiv.phaseProjection_apply,hx,zero_div,zero_smul,sub_zero]

/-- The exact physical normalization, landing in the original phase kernel. -/
def normalize (m : E →L[ℂ] ℂ) (hm : m≠0) (x : P × E) :
    (phaseFunctional (A := P) m).ker :=
  projection m hm (x.1,normalizeScalar m x.2)

theorem normalize_original (m : E →L[ℂ] ℂ) (hm : m≠0) (x : P × E) :
    (normalize m hm x).val=(x.1,normalizeScalar m x.2) := by
  apply projection_fix
  change (m (normalizeScalar m x.2)).im=0
  by_cases hx : m x.2=0
  · simp only [normalizeScalar,hx,norm_zero,Complex.ofReal_zero,div_zero,zero_smul,map_zero,Complex.zero_im]
  · rw [functional_normalizeScalar m hx]
    rfl

theorem normalize_contDiffAt (m : E →L[ℂ] ℂ) (hm : m≠0) (x : P × E)
    (hx : m x.2≠0) : ContDiffAt ℝ ∞ (normalize (P := P) m hm) x :=
  (projection m hm).contDiff.contDiffAt.comp x
    (contDiffAt_fst.prodMk ((normalizeScalar_contDiffAt m hx).comp x contDiffAt_snd))

/-- Actual smooth changes between the two inherited real hyperplane models.
The domain is the full functional-nonzero overlap, not a presumed quotient chart. -/
theorem between_contDiffOn (l m : E →L[ℂ] ℂ) (hm : m≠0) :
    ContDiffOn ℝ ∞ (fun x : (phaseFunctional (A := P) l).ker => normalize m hm x.val)
      {x | m x.val.2≠0} := by
  intro x hx
  exact ((normalize_contDiffAt m hm x.val hx).comp x
    (phaseFunctional (A := P) l).ker.subtypeL.contDiff.contDiffAt).contDiffWithinAt

end IndexTheory.Index.PhysicalPhaseNormalization
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.PhysicalPhaseNormalization.between_contDiffOn
#print axioms IndexTheory.Index.PhysicalPhaseNormalization.between_contDiffOn
#lint- only unusedArguments simpNF synTaut

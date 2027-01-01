import IndexTheory.Index.PositiveHalfspaceChart

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RetainedAtlasExtensions
open Set Topology Filter
open scoped ContDiff
open FixedBoundaryModel RetainedHalfspaceAtlas PositiveHalfspaceChart
variable {X Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Q]

/-- Exact open domain for the logarithmic interior-model coordinate. -/
def logDomain (U : Set (X × ℝ)) : Set (X × ℝ) :=
  {p | 0<p.2 ∧ ambientLog p ∈ U}

theorem isOpen_logDomain {U : Set (X × ℝ)} (hU : IsOpen U) : IsOpen (logDomain U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hn : {p : X × ℝ | 0 < p.2} ∈ 𝓝 p :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds hp.1
  have hc := (ambientLog_smooth.contDiffAt hn).continuousAt
  exact inter_mem hn (hc.preimage_mem_nhds (hU.mem_nhds hp.2))

/-- Interior/interior compatibility follows from the genuine old whole-overlap
smooth transition, after putting both charts into the positive halfspace. -/
def interior_interior_extension
    (e f : OpenPartialHomeomorph Q (X × ℝ))
    (hs : ContDiffOn ℝ ∞ (e.symm.trans f) (e.symm.trans f).source) :
    AmbientExtension ((interiorChart e).symm.trans (interiorChart f)) where
  map := ambientExp ∘ (e.symm.trans f) ∘ ambientLog
  domain := logDomain (e.symm.trans f).source
  open_domain := isOpen_logDomain (e.symm.trans f).open_source
  smooth := ambientExp_smooth.comp_contDiffOn
    (hs.comp (ambientLog_smooth.mono (fun _ hp => hp.1)) (fun _ hp => hp.2))
  source_mem := fun _ hp => ⟨hp.1.1,hp.1.2,hp.2.1⟩
  formula := fun _ _ => rfl

/-- Boundary/interior compatibility uses the proved actual mixed extension;
only the target interior model is changed by the positive exponential chart. -/
def boundary_interior_extension
    (e : OpenPartialHomeomorph Q (Halfspace X)) (f : OpenPartialHomeomorph Q (X × ℝ))
    (t : OpenPartialHomeomorph (X × ℝ) (X × ℝ))
    (hs : ContDiffOn ℝ ∞ t t.source)
    (hsource : (e.symm.trans f).source=Subtype.val ⁻¹' t.source)
    (hforward : ∀ p ∈ (e.symm.trans f).source, (e.symm.trans f) p=t p.val) :
    AmbientExtension (e.symm.trans (interiorChart f)) where
  map := ambientExp ∘ t
  domain := t.source
  open_domain := t.open_source
  smooth := ambientExp_smooth.comp_contDiffOn hs
  source_mem := fun p hp => by
    have ho : p ∈ (e.symm.trans f).source := ⟨hp.1,hp.2.1⟩
    rw [hsource] at ho
    exact ho
  formula := fun p hp => congrArg ambientExp (hforward p ⟨hp.1,hp.2.1⟩)

/-- The reverse interior/boundary change extends smoothly on its complete
positive logarithmic domain, using the actual reverse quotient identity. -/
def interior_boundary_extension
    (e : OpenPartialHomeomorph Q (Halfspace X)) (f : OpenPartialHomeomorph Q (X × ℝ))
    (t : OpenPartialHomeomorph (X × ℝ) (X × ℝ))
    (hs : ContDiffOn ℝ ∞ t.symm t.target)
    (htarget : (f.symm.trans e).source=t.target)
    (hinverse : ∀ v ∈ (f.symm.trans e).source, ((f.symm.trans e) v).val=t.symm v) :
    AmbientExtension ((interiorChart f).symm.trans e) where
  map := t.symm ∘ ambientLog
  domain := logDomain t.target
  open_domain := isOpen_logDomain t.open_target
  smooth := hs.comp (ambientLog_smooth.mono (fun _ hp => hp.1)) (fun _ hp => hp.2)
  source_mem := fun p hp => by
    refine ⟨hp.1.1,?_⟩
    have ho : ambientLog p.val ∈ (f.symm.trans e).source := ⟨hp.1.2,hp.2⟩
    rw [htarget] at ho
    exact ho
  formula := fun p hp => hinverse (ambientLog p.val) ⟨hp.1.2,hp.2⟩

end IndexTheory.Index.RetainedAtlasExtensions
#lint- only unusedArguments simpNF synTaut

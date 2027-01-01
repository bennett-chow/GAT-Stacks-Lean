import IndexTheory.Index.PhysicalOpenPhaseTransition
import IndexTheory.Index.PhysicalPhaseCommonModel
import IndexTheory.Index.FixedQuotientAtlas

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.PhysicalAmbientQuotientManifold
open Set Topology RegularPhaseSlice PhysicalOpenPhaseDomain
open scoped ContDiff Manifold
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  (S : Set (P × E)) (u : E)
  (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
  [a : MulAction Circle S] (hc : ContinuousSMul Circle S)
  (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
  (hopen : IsOpen S)

/-- Every actual quotient point has a genuine ambient phase chart. -/
structure Witness (q : UniversalCircleQuotient4.orbitQuotient a) where
  functional : E →L[ℂ] ℂ
  nonzero : functional≠0
  domainNonempty : Nonempty (domain S u functional)
  covers : let := domainNonempty
    q ∈ (PhysicalOpenPhaseChart.chart S u hS a hc ha functional hopen).source

theorem nonempty_witness (hn : ∀ x:S, u+x.val.2≠0)
    (q : UniversalCircleQuotient4.orbitQuotient a) :
    Nonempty (Witness S u hS hc ha hopen q) := by
  obtain ⟨l,j,_,_,hr,hq⟩ :=
    PhysicalSliceQuotientAtlas.slice_patches_cover S u hS a hc ha hn q
  obtain ⟨y,hy⟩ := hq
  have hl : l≠0 := by
    intro hz
    have hp := y.property.2
    simp only [hz,zero_apply,Complex.zero_re,lt_self_iff_false] at hp
  let hne : Nonempty (domain S u l) := ⟨(sliceHomeomorph S u l).symm y⟩
  refine ⟨⟨l,hl,hne,?_⟩⟩
  dsimp only
  let := hne
  rw [PhysicalOpenPhaseChart.chart_source,← hr]
  exact ⟨y,hy⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] a in
/-- An actual reference functional exists without assuming nontriviality of
the spinor space. The empty original configuration locus needs no chart. -/
theorem exists_reference (hn : ∀ x:S, u+x.val.2≠0) :
    ∃ l₀ : E →L[ℂ] ℂ, Nonempty S → l₀≠0 := by
  by_cases hs : Nonempty S
  · let x : S := Classical.choice hs
    obtain ⟨l,_,hl⟩ := exists_dual_vector ℂ (u+x.val.2) (norm_ne_zero_iff.mpr (hn x))
    refine ⟨l,fun _ hz => ?_⟩
    have hzero : l (u+x.val.2)=0 := congrArg (fun L : E →L[ℂ] ℂ => L (u+x.val.2)) hz
    have he : (‖u+x.val.2‖ : ℂ)=0 := hl.symm.trans hzero
    exact norm_ne_zero_iff.mpr (hn x) (Complex.ofReal_eq_zero.mp he)
  · exact ⟨0,fun h => (hs h).elim⟩

variable (l₀ : E →L[ℂ] ℂ) (h₀ : Nonempty S → l₀≠0)

/-- All actual ambient charts use one fixed ORIGINAL real hyperplane model. -/
def Witness.fixedChart {q : UniversalCircleQuotient4.orbitQuotient a}
    (w : Witness S u hS hc ha hopen q) :
    OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient a)
      (phaseFunctional (A := P) l₀).ker :=
  let := w.domainNonempty
  FixedQuotientAtlas.chart
    (PhysicalOpenPhaseChart.chart S u hS a hc ha w.functional hopen)
    (PhysicalPhaseCommonModel.coordinates w.functional l₀ w.nonzero (h₀ ⟨q.out⟩))

theorem Witness.fixedChart_covers {q : UniversalCircleQuotient4.orbitQuotient a}
    (w : Witness S u hS hc ha hopen q) : q ∈ (w.fixedChart S u hS hc ha hopen l₀ h₀).source := by
  let := w.domainNonempty
  simpa only [Witness.fixedChart,FixedQuotientAtlas.chart_source] using w.covers

theorem Witness.fixedChart_transition {p q : UniversalCircleQuotient4.orbitQuotient a}
    (w : Witness S u hS hc ha hopen p) (v : Witness S u hS hc ha hopen q) :
    ContDiffOn ℝ ∞ ((w.fixedChart S u hS hc ha hopen l₀ h₀).symm.trans
      (v.fixedChart S u hS hc ha hopen l₀ h₀))
      ((w.fixedChart S u hS hc ha hopen l₀ h₀).symm.trans
        (v.fixedChart S u hS hc ha hopen l₀ h₀)).source := by
  let := w.domainNonempty
  let := v.domainNonempty
  exact FixedQuotientAtlas.transition_smooth _ _ _ _
    (PhysicalOpenPhaseTransition.transition_contDiffOn S u hS hc ha hopen
      w.functional v.functional v.nonzero)

@[instance_reducible] def chartedSpace
    (w : ∀ q : UniversalCircleQuotient4.orbitQuotient a, Witness S u hS hc ha hopen q) :
    ChartedSpace (phaseFunctional (A := P) l₀).ker (UniversalCircleQuotient4.orbitQuotient a) where
  atlas := range (fun q => (w q).fixedChart S u hS hc ha hopen l₀ h₀)
  chartAt q := (w q).fixedChart S u hS hc ha hopen l₀ h₀
  mem_chart_source q := (w q).fixedChart_covers S u hS hc ha hopen l₀ h₀
  chart_mem_atlas q := ⟨q,rfl⟩

/-- Smoothness of the entire original invariant-open physical quotient is
constructed from actual phase charts and their full-overlap formulas. -/
theorem isManifold
    (w : ∀ q : UniversalCircleQuotient4.orbitQuotient a, Witness S u hS hc ha hopen q) :
    let := chartedSpace S u hS hc ha hopen l₀ h₀ w
    IsManifold 𝓘(ℝ,(phaseFunctional (A := P) l₀).ker) ∞
      (UniversalCircleQuotient4.orbitQuotient a) := by
  let := chartedSpace S u hS hc ha hopen l₀ h₀ w
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨p,rfl⟩ := he
  obtain ⟨q,rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.comp_id,Function.id_comp,range_id,preimage_id,inter_univ] using
    (w p).fixedChart_transition S u hS hc ha hopen l₀ h₀ (w q)

end IndexTheory.Index.PhysicalAmbientQuotientManifold
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.PhysicalAmbientQuotientManifold.isManifold
#print axioms IndexTheory.Index.PhysicalAmbientQuotientManifold.isManifold
#lint- only unusedArguments simpNF synTaut

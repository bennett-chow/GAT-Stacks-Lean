import IndexTheory.Index.RetainedAtlasExtensions

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RetainedMixedAtlas
open Set Topology
open scoped ContDiff
open FixedBoundaryModel PositiveHalfspaceChart RetainedHalfspaceAtlas RetainedAtlasExtensions
variable {X Q B I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Q]

/-- Exact analytic mixed compatibility data, before positive interior-model
conversion. These are the already-proved whole-overlap extension contracts. -/
def MixedCompatible (e : OpenPartialHomeomorph Q (Halfspace X))
    (f : OpenPartialHomeomorph Q (X × ℝ)) : Prop :=
  ∃ t : OpenPartialHomeomorph (X × ℝ) (X × ℝ),
    ContDiffOn ℝ ∞ t t.source ∧ ContDiffOn ℝ ∞ t.symm t.target ∧
    (e.symm.trans f).source=Subtype.val ⁻¹' t.source ∧
    (f.symm.trans e).source=t.target ∧
    (∀ p ∈ (e.symm.trans f).source, (e.symm.trans f) p=t p.val) ∧
    ∀ v ∈ (f.symm.trans e).source, ((f.symm.trans e) v).val=t.symm v

/-- Combine actual boundary charts with actual interior charts in the SAME
halfspace model. Interior conversion changes coordinates only. -/
def family (b : B → OpenPartialHomeomorph Q (Halfspace X))
    (i : I → OpenPartialHomeomorph Q (X × ℝ)) : B ⊕ I → OpenPartialHomeomorph Q (Halfspace X) :=
  Sum.elim b (fun z => interiorChart (i z))

omit [NormedSpace ℝ X] in
theorem family_covers (b : B → OpenPartialHomeomorph Q (Halfspace X))
    (i : I → OpenPartialHomeomorph Q (X × ℝ))
    (hcover : ∀ q : Q, (∃ z, q ∈ (b z).source) ∨ (∃ z, q ∈ (i z).source)) :
    ∀ q : Q, ∃ z, q ∈ (family b i z).source := by
  intro q
  rcases hcover q with ⟨z,hz⟩ | ⟨z,hz⟩
  · exact ⟨Sum.inl z,hz⟩
  · exact ⟨Sum.inr z,by simpa only [family,Sum.elim_inr,interiorChart_source] using hz⟩

/-- All four compatibility cases are produced from the actual boundary,
interior and mixed transition theorems. -/
theorem family_extensions (b : B → OpenPartialHomeomorph Q (Halfspace X))
    (i : I → OpenPartialHomeomorph Q (X × ℝ))
    (hbb : ∀ p q, Nonempty (AmbientExtension ((b p).symm.trans (b q))))
    (hii : ∀ p q, ContDiffOn ℝ ∞ ((i p).symm.trans (i q)) ((i p).symm.trans (i q)).source)
    (hbi : ∀ p q, MixedCompatible (b p) (i q)) :
    ∀ p q : B ⊕ I, Nonempty (AmbientExtension ((family b i p).symm.trans (family b i q))) := by
  intro p q
  cases p with
  | inl p =>
    cases q with
    | inl q => exact hbb p q
    | inr q =>
      obtain ⟨t,ht,hti,hs,_,hf,_⟩ := hbi p q
      exact ⟨boundary_interior_extension (b p) (i q) t ht hs hf⟩
  | inr p =>
    cases q with
    | inl q =>
      obtain ⟨t,_,hti,_,ht,_,hi⟩ := hbi q p
      exact ⟨interior_boundary_extension (b q) (i p) t hti ht hi⟩
    | inr q => exact ⟨interior_interior_extension (i p) (i q) (hii p q)⟩

/-- Actual union coverage selects charts on the existing carrier and topology;
no alternative topology or nonempty indexing assumption is introduced. -/
def selectedChart (b : B → OpenPartialHomeomorph Q (Halfspace X))
    (i : I → OpenPartialHomeomorph Q (X × ℝ))
    (hcover : ∀ q : Q, (∃ z, q ∈ (b z).source) ∨ (∃ z, q ∈ (i z).source))
    (q : Q) : OpenPartialHomeomorph Q (Halfspace X) :=
  family b i (Classical.choose (family_covers b i hcover q))

omit [NormedSpace ℝ X] in
theorem selectedChart_source (b : B → OpenPartialHomeomorph Q (Halfspace X))
    (i : I → OpenPartialHomeomorph Q (X × ℝ))
    (hcover : ∀ q : Q, (∃ z, q ∈ (b z).source) ∨ (∃ z, q ∈ (i z).source)) (q : Q) :
    q ∈ (selectedChart b i hcover q).source := Classical.choose_spec (family_covers b i hcover q)

/-- The atlas retains EVERY supplied boundary and interior chart, while the
pointwise cover chooses only chartAt. Thus exact boundary charts remain
available for subsequent boundary identification and orientation work. -/
@[instance_reducible] def mixedChartedSpace
    (b : B → OpenPartialHomeomorph Q (Halfspace X))
    (i : I → OpenPartialHomeomorph Q (X × ℝ))
    (hcover : ∀ q : Q, (∃ z, q ∈ (b z).source) ∨ (∃ z, q ∈ (i z).source)) :
    ChartedSpace (Halfspace X) Q where
  atlas := range (family b i)
  chartAt := selectedChart b i hcover
  mem_chart_source := selectedChart_source b i hcover
  chart_mem_atlas _ := ⟨_,rfl⟩

omit [NormedSpace ℝ X] in
theorem boundary_mem_atlas (b : B → OpenPartialHomeomorph Q (Halfspace X))
    (i : I → OpenPartialHomeomorph Q (X × ℝ))
    (hcover : ∀ q : Q, (∃ z, q ∈ (b z).source) ∨ (∃ z, q ∈ (i z).source)) (z : B) :
    b z ∈ (mixedChartedSpace b i hcover).atlas := ⟨Sum.inl z,rfl⟩

omit [NormedSpace ℝ X] in
theorem interior_mem_atlas (b : B → OpenPartialHomeomorph Q (Halfspace X))
    (i : I → OpenPartialHomeomorph Q (X × ℝ))
    (hcover : ∀ q : Q, (∃ z, q ∈ (b z).source) ∨ (∃ z, q ∈ (i z).source)) (z : I) :
    interiorChart (i z) ∈ (mixedChartedSpace b i hcover).atlas := ⟨Sum.inr z,rfl⟩

/-- Native smooth halfspace atlas assembly from an explicit actual cover and
proved whole-overlap compatibility. The global cover premise is retained until
original frontier/interior producers supply it. Orientation remains separate. -/
theorem isManifold_of_mixed_cover (b : B → OpenPartialHomeomorph Q (Halfspace X))
    (i : I → OpenPartialHomeomorph Q (X × ℝ))
    (hcover : ∀ q : Q, (∃ z, q ∈ (b z).source) ∨ (∃ z, q ∈ (i z).source))
    (hbb : ∀ p q, Nonempty (AmbientExtension ((b p).symm.trans (b q))))
    (hii : ∀ p q, ContDiffOn ℝ ∞ ((i p).symm.trans (i q)) ((i p).symm.trans (i q)).source)
    (hbi : ∀ p q, MixedCompatible (b p) (i q)) :
    @IsManifold ℝ _ (X × ℝ) _ _ (Halfspace X) _ (RetainedHalfspaceModel.model X) ∞ Q _
      (mixedChartedSpace b i hcover) := by
  let := mixedChartedSpace b i hcover
  apply isManifold_of_contDiffOn
  intro a d ha hd
  obtain ⟨p,rfl⟩ := ha
  obtain ⟨q,rfl⟩ := hd
  exact (Classical.choice (family_extensions b i hbb hii hbi p q)).contDiffOn_model

end IndexTheory.Index.RetainedMixedAtlas
#lint- only unusedArguments simpNF synTaut

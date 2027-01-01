import IndexTheory.Index.RetainedHalfspaceModel

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RetainedHalfspaceAtlas
open Set Topology
open scoped ContDiff
open FixedBoundaryModel RetainedHalfspaceModel
variable {X Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Q]

/-- A proved ambient extension of the WHOLE actual halfspace coordinate
change, with its open smooth domain and exact point formula. -/
structure AmbientExtension (t : OpenPartialHomeomorph (Halfspace X) (Halfspace X)) where
  map : X × ℝ → X × ℝ
  domain : Set (X × ℝ)
  open_domain : IsOpen domain
  smooth : ContDiffOn ℝ ∞ map domain
  source_mem : ∀ v ∈ t.source, v.val ∈ domain
  formula : ∀ v ∈ t.source, (t v).val=map v.val

/-- Existing actual ambient transition theorems provide this extension
without assuming chart compatibility or a manifold structure. -/
def AmbientExtension.of_ambient
    (t : OpenPartialHomeomorph (Halfspace X) (Halfspace X))
    (a : OpenPartialHomeomorph (X × ℝ) (X × ℝ))
    (ha : ContDiffOn ℝ ∞ a a.source)
    (hsource : t.source=Subtype.val ⁻¹' a.source)
    (hformula : ∀ v ∈ t.source, (t v).val=a v.val) : AmbientExtension t where
  map := a
  domain := a.source
  open_domain := a.open_source
  smooth := ha
  source_mem := fun v hv => by rw [hsource] at hv; exact hv
  formula := hformula

/-- The actual ambient extension proves the precise model-with-corners
smoothness condition on the entire original halfspace chart overlap. -/
theorem AmbientExtension.contDiffOn_model
    {t : OpenPartialHomeomorph (Halfspace X) (Halfspace X)} (h : AmbientExtension t) :
    ContDiffOn ℝ ∞ (model X ∘ t ∘ (model X).symm)
      ((model X).symm ⁻¹' t.source ∩ range (model X)) := by
  have hval (x : X × ℝ) (hx : x ∈ range (model X)) : ((model X).symm x).val=x := by
    have hn : 0≤x.2 := by rw [model_range] at hx; exact hx
    exact Prod.ext rfl (max_eq_left hn)
  have hsub : (model X).symm ⁻¹' t.source ∩ range (model X) ⊆ h.domain := by
    intro x hx
    have hm := h.source_mem _ hx.1
    rw [hval x hx.2] at hm
    exact hm
  apply (h.smooth.mono hsub).congr
  intro x hx
  exact (h.formula _ hx.1).trans (congrArg h.map (hval x hx.2))

/-- A family of actual original-topology halfspace charts covering every point
constructs a charted space on that SAME carrier and topology. Empty spaces
are allowed; no nonemptiness or compactness premise is inserted. -/
@[instance_reducible] def chartedSpace
    (e : Q → OpenPartialHomeomorph Q (Halfspace X)) (hcenter : ∀ q, q ∈ (e q).source) :
    ChartedSpace (Halfspace X) Q where
  atlas := range e
  chartAt := e
  mem_chart_source := hcenter
  chart_mem_atlas q := ⟨q,rfl⟩

/-- An explicit actual cover and proved whole-overlap ambient extensions
produce the native smooth manifold-with-corners structure. The explicit cover
remains an input until actual boundary/interior producers discharge it; no
quotient manifold or orientation is assumed. -/
theorem isManifold_from_extensions
    (e : Q → OpenPartialHomeomorph Q (Halfspace X)) (hcenter : ∀ q, q ∈ (e q).source)
    (hext : ∀ p q, Nonempty (AmbientExtension ((e p).symm.trans (e q)))) :
    @IsManifold ℝ _ (X × ℝ) _ _ (Halfspace X) _ (model X) ∞ Q _ (chartedSpace e hcenter) := by
  let := chartedSpace e hcenter
  apply isManifold_of_contDiffOn
  intro a b ha hb
  obtain ⟨p,rfl⟩ := ha
  obtain ⟨q,rfl⟩ := hb
  exact (Classical.choice (hext p q)).contDiffOn_model

end IndexTheory.Index.RetainedHalfspaceAtlas
#lint- only unusedArguments simpNF synTaut

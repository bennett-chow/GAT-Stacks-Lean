import IndexTheory.Index.FixedFiniteDimensionalModel
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.FixedQuotientAtlas
open Set Topology
open scoped ContDiff Manifold
variable {Q X Y H : Type*} [TopologicalSpace Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Postcomposition changes only the parameter model, never the quotient carrier or topology. -/
def chart (e : OpenPartialHomeomorph Q X) (c : X ≃L[ℝ] H) : OpenPartialHomeomorph Q H :=
  e.trans c.toHomeomorph.toOpenPartialHomeomorph

@[simp] theorem chart_source (e : OpenPartialHomeomorph Q X) (c : X ≃L[ℝ] H) :
    (chart e c).source=e.source := by simp [chart]

@[simp] theorem chart_target (e : OpenPartialHomeomorph Q X) (c : X ≃L[ℝ] H) :
    (chart e c).target=c.symm ⁻¹' e.target := by simp [chart]

@[simp] theorem chart_apply (e : OpenPartialHomeomorph Q X) (c : X ≃L[ℝ] H) (q : Q) :
    chart e c q=c (e q) := rfl

@[simp] theorem chart_symm_apply (e : OpenPartialHomeomorph Q X) (c : X ≃L[ℝ] H) (v : H) :
    (chart e c).symm v=e.symm (c.symm v) := rfl

/-- The whole quotient-chart overlap has exactly the transported original domain. -/
theorem transition_source (e : OpenPartialHomeomorph Q X) (e' : OpenPartialHomeomorph Q Y)
    (c : X ≃L[ℝ] H) (d : Y ≃L[ℝ] H) :
    ((chart e c).symm.trans (chart e' d)).source=c.symm ⁻¹' (e.symm.trans e').source := by
  ext v
  simp

/-- Smoothness of the genuine kernel transition gives smoothness in the common model. -/
theorem transition_smooth (e : OpenPartialHomeomorph Q X) (e' : OpenPartialHomeomorph Q Y)
    (c : X ≃L[ℝ] H) (d : Y ≃L[ℝ] H)
    (ht : ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source) :
    ContDiffOn ℝ ∞ ((chart e c).symm.trans (chart e' d))
      ((chart e c).symm.trans (chart e' d)).source := by
  rw [transition_source]
  exact d.contDiff.comp_contDiffOn
    (ht.comp c.symm.contDiff.contDiffOn (fun _ hv => hv))

/-- Restricting actual smooth quotient changes to an open locus preserves smoothness. -/
theorem subtype_transition_smooth {U : TopologicalSpace.Opens Q}
    (hU : Nonempty U) (e e' : OpenPartialHomeomorph Q H)
    (ht : ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source) :
    ContDiffOn ℝ ∞ ((e.subtypeRestr hU).symm.trans (e'.subtypeRestr hU))
      ((e.subtypeRestr hU).symm.trans (e'.subtypeRestr hU)).source := by
  have hsub : ((e.subtypeRestr hU).symm.trans (e'.subtypeRestr hU)).source ⊆
      (e.symm.trans e').source := by
    intro v hv
    refine ⟨e.subtypeRestr_target_subset hU hv.1,?_⟩
    have hv' := hv.2
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hv'
    change ((e.subtypeRestr hU).symm v).val ∈ e'.source at hv'
    have heq : ((e.subtypeRestr hU).symm v).val=e.symm v := e.subtypeRestr_symm_apply hU hv.1
    rwa [heq] at hv'
  apply (ht.mono hsub).congr
  intro v hv
  change e' (((e.subtypeRestr hU).symm v).val)=e' (e.symm v)
  exact congrArg e' (e.subtypeRestr_symm_apply hU hv.1)

/-- A family of genuine charts covering an open subset provides its charted structure.
Each chart is restricted with the inherited subtype topology. Empty loci are allowed. -/
@[instance_reducible] def chartedSpace {U : TopologicalSpace.Opens Q}
    (e : U → OpenPartialHomeomorph Q H) (hcenter : ∀ q : U, q.val ∈ (e q).source) :
    ChartedSpace H U where
  atlas := range (fun q : U => (e q).subtypeRestr (s := U) ⟨q⟩)
  chartAt q := (e q).subtypeRestr (s := U) ⟨q⟩
  mem_chart_source q := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hcenter q
  chart_mem_atlas q := ⟨q,rfl⟩

/-- A covering family with actual whole-overlap smooth changes gives a genuine
smooth structure on the open subtype, with no manifold premise. -/
theorem isManifold {U : TopologicalSpace.Opens Q}
    (e : U → OpenPartialHomeomorph Q H) (hcenter : ∀ q : U, q.val ∈ (e q).source)
    (hsmooth : ∀ p q : U, ContDiffOn ℝ ∞ ((e p).symm.trans (e q))
      ((e p).symm.trans (e q)).source) :
    @IsManifold ℝ _ H _ _ H _ (𝓘(ℝ,H)) ∞ U _ (chartedSpace e hcenter) := by
  let := chartedSpace e hcenter
  apply isManifold_of_contDiffOn
  intro a b ha hb
  obtain ⟨p,rfl⟩ := ha
  obtain ⟨q,rfl⟩ := hb
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.comp_id,Function.id_comp,range_id,preimage_id,inter_univ] using
    subtype_transition_smooth (U := U) ⟨p⟩ (e p) (e q) (hsmooth p q)
end IndexTheory.Index.FixedQuotientAtlas
#lint- only unusedArguments simpNF synTaut

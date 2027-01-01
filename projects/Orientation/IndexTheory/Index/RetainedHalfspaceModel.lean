import IndexTheory.Index.FixedBoundaryModel
import Mathlib.Geometry.Manifold.Instances.Real

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RetainedHalfspaceModel
open Set Topology
open FixedBoundaryModel
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The literal inherited tangent-times-radius halfspace is itself a model
with corners. The ambient space retains its original maximum product norm;
the radial coordinate is neither permuted nor replaced. -/
def model (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ModelWithCorners ℝ (X × ℝ) (Halfspace X) where
  toFun := Subtype.val
  invFun p := ⟨(p.1,max p.2 0),le_max_right _ _⟩
  source := univ
  target := {p | 0≤p.2}
  map_source' p _ := p.property
  map_target' _ _ := mem_univ _
  left_inv' p _ := by
    apply Subtype.ext
    exact Prod.ext rfl (max_eq_left p.property)
  right_inv' p hp := Prod.ext rfl (max_eq_left hp)
  source_eq := rfl
  convex_range' := by
    simp only [instIsRCLikeNormedField,↓reduceDIte]
    apply Convex.convex_isRCLikeNormedField
    change Convex ℝ (range (Subtype.val : Halfspace X → X × ℝ))
    rw [show range (Subtype.val : Halfspace X → X × ℝ)={p | 0≤p.2} from Subtype.range_coe]
    rw [show {p : X × ℝ | 0≤p.2}=(univ : Set X) ×ˢ Ici (0:ℝ) by ext p; simp]
    exact (convex_univ : Convex ℝ (univ : Set X)).prod (convex_Ici (0:ℝ))
  nonempty_interior' := by
    change (interior (range (Subtype.val : Halfspace X → X × ℝ))).Nonempty
    rw [show range (Subtype.val : Halfspace X → X × ℝ)={p | 0≤p.2} from Subtype.range_coe]
    have he : {p : X × ℝ | 0≤p.2}=(univ : Set X) ×ˢ Ici (0:ℝ) := by ext p; simp
    rw [he,interior_prod_eq,interior_univ,interior_Ici]
    exact ⟨(0,1),mem_univ _,by norm_num⟩
  continuous_toFun := continuous_subtype_val
  continuous_invFun := (continuous_fst.prodMk (continuous_snd.max continuous_const)).subtype_mk _

@[simp] theorem model_apply (p : Halfspace X) : model X p=p.val := rfl

@[simp] theorem model_symm_apply (p : X × ℝ) :
    (model X).symm p=⟨(p.1,max p.2 0),le_max_right _ _⟩ := rfl

theorem model_range : range (model X)={p : X × ℝ | 0≤p.2} := Subtype.range_coe

theorem interior_model_range : interior (range (model X))={p : X × ℝ | 0<p.2} := by
  rw [model_range]
  have he : {p : X × ℝ | 0≤p.2}=(univ : Set X) ×ˢ Ici (0:ℝ) := by ext p; simp
  rw [he,interior_prod_eq,interior_univ,interior_Ici]
  ext p
  simp

theorem frontier_model_range : frontier (range (model X))={p : X × ℝ | p.2=0} := by
  rw [frontier,interior_model_range,model_range,
    (isClosed_le continuous_const continuous_snd).closure_eq]
  ext p
  simp only [mem_sdiff,mem_ofPred_eq,not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.symm.le,h.le⟩⟩

end IndexTheory.Index.RetainedHalfspaceModel
#lint- only unusedArguments simpNF synTaut

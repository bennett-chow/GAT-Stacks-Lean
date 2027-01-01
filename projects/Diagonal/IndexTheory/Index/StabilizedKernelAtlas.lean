import IndexTheory.Index.SplitKernelFamily
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Tactic.Linter

/-! Genuine local vector-bundle charts for a continuous split family.
The fibers are the literal operator kernels. Every transition is computed
from the actual fixed projection and the actual varying inverse. -/
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.StabilizedKernelAtlas
open Set Topology Bundle
variable {B E F V : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (A : B → E →L[ℝ] F) (hA : Continuous A)
  (R : B → F →L[ℝ] E) (hR : ∀ b, (A b).comp (R b) = ContinuousLinearMap.id ℝ F)
  (e : ∀ b, V ≃L[ℝ] (A b).ker)

def baseSet (i : B) : Set B := A ⁻¹' SplitKernelFamily.domain (A i) (R i) (hR i)

include hA in
theorem isOpen_baseSet (i : B) : IsOpen (baseSet A R hR i) :=
  (SplitKernelFamily.isOpen_domain _ _ _).preimage hA

omit [TopologicalSpace B] [CompleteSpace E] in
theorem center_mem_baseSet (i : B) : i ∈ baseSet A R hR i :=
  SplitKernelFamily.center_mem_domain _ _ _

def coordinate (i : B) : E →L[ℝ] V :=
  (e i).symm.toContinuousLinearMap.comp (SplitSubmersionLevelSet.kernelProjection (A i) (R i) (hR i))

def frame (i b : B) : V →L[ℝ] E :=
  (SplitKernelFamily.frame (A i) (R i) (hR i) (A b)).comp (e i).toContinuousLinearMap

omit [TopologicalSpace B] [CompleteSpace E] in
theorem frame_kernel {i b : B} (hb : b ∈ baseSet A R hR i) (v : V) :
    A b (frame A R hR e i b v) = 0 :=
  SplitKernelFamily.frame_kernel _ _ _ hb (e i v)

omit [TopologicalSpace B] [CompleteSpace E] in
theorem coordinate_frame {i b : B} (hb : b ∈ baseSet A R hR i) (v : V) :
    coordinate A R hR e i (frame A R hR e i b v) = v := by
  change (e i).symm (SplitSubmersionLevelSet.kernelProjection _ _ _
    (SplitKernelFamily.frame _ _ _ _ (e i v))) = v
  rw [SplitKernelFamily.projection_frame _ _ _ hb, ContinuousLinearEquiv.symm_apply_apply]

omit [TopologicalSpace B] [CompleteSpace E] in
theorem frame_coordinate {i b : B} (hb : b ∈ baseSet A R hR i) (x : (A b).ker) :
    frame A R hR e i b (coordinate A R hR e i x) = x := by
  change SplitKernelFamily.frame _ _ _ _
    (e i ((e i).symm (SplitSubmersionLevelSet.kernelProjection _ _ _ x))) = x
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact SplitKernelFamily.frame_projection _ _ _ hb x

include hA in
theorem continuousOn_frame (i : B) : ContinuousOn (frame A R hR e i) (baseSet A R hR i) := by
  exact ((SplitKernelFamily.continuousOn_frame (A i) (R i) (hR i)).comp hA.continuousOn
    (fun _ hb => hb)).clm_comp continuousOn_const

/-- The genuine transition cocycle on a common finite-dimensional model. -/
def core : VectorBundleCore ℝ B V B where
  baseSet := baseSet A R hR
  isOpen_baseSet := isOpen_baseSet A hA R hR
  indexAt := id
  mem_baseSet_at := center_mem_baseSet A R hR
  coordChange i j b := (coordinate A R hR e j).comp (frame A R hR e i b)
  coordChange_self i b hb v := coordinate_frame A R hR e hb v
  continuousOn_coordChange i j :=
    continuousOn_const.clm_comp ((continuousOn_frame A hA R hR e i).mono inter_subset_left)
  coordChange_comp i j k b hb v := by
    change coordinate A R hR e k
      (frame A R hR e j b (coordinate A R hR e j (frame A R hR e i b v))) =
        coordinate A R hR e k (frame A R hR e i b v)
    rw [frame_coordinate A R hR e hb.1.2 ⟨_,frame_kernel A R hR e hb.1.1 v⟩]

/-- The source is an open-base piece of the ORIGINAL ambient kernel set. -/
abbrev LocalTotal (i : B) :=
  {bx : B × E // bx.1 ∈ baseSet A R hR i ∧ A bx.1 bx.2 = 0}

/-- A base-preserving homeomorphism on actual kernel pairs. -/
def localHomeomorph (i : B) : LocalTotal A R hR i ≃ₜ (baseSet A R hR i) × V where
  toFun bx := (⟨bx.val.1,bx.property.1⟩,coordinate A R hR e i bx.val.2)
  invFun bv := ⟨(bv.1.val,frame A R hR e i bv.1.val bv.2),
    bv.1.property,frame_kernel A R hR e bv.1.property bv.2⟩
  left_inv bx := Subtype.ext (Prod.ext rfl
    (frame_coordinate A R hR e bx.property.1 ⟨bx.val.2,bx.property.2⟩))
  right_inv bv := Prod.ext rfl (coordinate_frame A R hR e bv.1.property bv.2)
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((coordinate A R hR e i).continuous.comp (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := by
    have hf : Continuous (fun bv : (baseSet A R hR i) × V => frame A R hR e i bv.1.val) :=
      (continuousOn_frame A hA R hR e i).domRestrict.comp continuous_fst
    exact ((continuous_subtype_val.comp continuous_fst).prodMk
      (hf.clm_apply continuous_snd)).subtype_mk _

theorem localHomeomorph_base (i : B) (bx : LocalTotal A R hR i) :
    ((localHomeomorph A hA R hR e i bx).1 : B) = bx.val.1 := rfl

/-- The global total space keeps the ambient product topology and equation. -/
abbrev ActualTotal := {bx : B × E // A bx.1 bx.2 = 0}

def totalEquiv : (core A hA R hR e).TotalSpace ≃ ActualTotal A where
  toFun z := ⟨(z.1,(e z.1 z.2 : E)),(e z.1 z.2).property⟩
  invFun bx := ⟨bx.val.1,(e bx.val.1).symm ⟨bx.val.2,bx.property⟩⟩
  left_inv z := by
    cases z with
    | mk b v =>
      change (⟨b,(e b).symm (e b v)⟩ : (core A hA R hR e).TotalSpace) = ⟨b,v⟩
      exact congrArg (fun w : V => (⟨b,w⟩ : (core A hA R hR e).TotalSpace))
        ((e b).symm_apply_apply v)
  right_inv bx := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact congrArg Subtype.val ((e bx.val.1).apply_symm_apply ⟨bx.val.2,bx.property⟩)

/-- The abstract core chart is exactly the actual fixed kernel projection. -/
theorem localTriv_coordinate (i : B) (z : (core A hA R hR e).TotalSpace) :
    ((core A hA R hR e).localTriv i z).2 =
      coordinate A R hR e i ((totalEquiv A hA R hR e z).val.2) := by
  change coordinate A R hR e i (SplitKernelFamily.frame (A z.1) (R z.1) (hR z.1)
    (A z.1) (e z.1 z.2)) = _
  rw [SplitKernelFamily.frame_center]
  rfl

theorem continuous_totalEquiv_symm : Continuous (totalEquiv A hA R hR e).symm := by
  apply continuous_iff_continuousAt.mpr
  intro bx
  let i := bx.val.1
  have hn : (fun y : ActualTotal A => y.val.1) ⁻¹' baseSet A R hR i ∈ 𝓝 bx :=
    ((isOpen_baseSet A hA R hR i).preimage
      (continuous_fst.comp continuous_subtype_val)).mem_nhds (center_mem_baseSet A R hR i)
  apply (((core A hA R hR e).localTriv i).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hn).mpr
  have heq : (fun y : ActualTotal A => (core A hA R hR e).localTriv i
      ((totalEquiv A hA R hR e).symm y)) =
      fun y => (y.val.1,coordinate A R hR e i y.val.2) := by
    funext y
    apply Prod.ext
    · rfl
    · rw [localTriv_coordinate, Equiv.apply_symm_apply]
  change ContinuousAt (fun y : ActualTotal A => (core A hA R hR e).localTriv i
    ((totalEquiv A hA R hR e).symm y)) bx
  rw [heq]
  exact ((continuous_fst.comp continuous_subtype_val).prodMk
    ((coordinate A R hR e i).continuous.comp (continuous_snd.comp continuous_subtype_val))).continuousAt

theorem continuous_totalEquiv : Continuous (totalEquiv A hA R hR e) := by
  have hp : Continuous (fun z : (core A hA R hR e).TotalSpace => z.1) :=
    (core A hA R hR e).continuous_proj
  have hv : Continuous (fun z : (core A hA R hR e).TotalSpace => (e z.1 z.2 : E)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    let i := z.1
    have hz : z ∈ ((core A hA R hR e).localTriv i).source :=
      center_mem_baseSet A R hR i
    have hf := (continuousOn_frame A hA R hR e i).continuousAt
      ((isOpen_baseSet A hA R hR i).mem_nhds (center_mem_baseSet A R hR i))
    have hg := (hf.comp hp.continuousAt).clm_apply
      (((core A hA R hR e).localTriv i).continuousAt hz).snd
    apply hg.congr_of_eventuallyEq
    filter_upwards [((core A hA R hR e).localTriv i).open_source.mem_nhds hz] with y hy
    change (e y.1 y.2 : E) = frame A R hR e i y.1 ((core A hA R hR e).localTriv i y).2
    rw [localTriv_coordinate]
    exact (frame_coordinate A R hR e hy (e y.1 y.2)).symm
  exact (hp.prodMk hv).subtype_mk _

/-- One total-space homeomorphism ties the vector bundle core to the literal
kernel family with its inherited ambient topology. -/
def totalHomeomorph : (core A hA R hR e).TotalSpace ≃ₜ ActualTotal A where
  toEquiv := totalEquiv A hA R hR e
  continuous_toFun := continuous_totalEquiv A hA R hR e
  continuous_invFun := continuous_totalEquiv_symm A hA R hR e

theorem totalHomeomorph_base (z : (core A hA R hR e).TotalSpace) :
    (totalHomeomorph A hA R hR e z).val.1 = z.1 := rfl

/-- On each fiber the global homeomorphism is the actual continuous linear
identification with the literal kernel, not only a topological bijection. -/
theorem totalHomeomorph_fiber (b : B) (v : V) :
    (totalHomeomorph A hA R hR e ⟨b,v⟩).val.2 = (e b v : E) := rfl

end IndexTheory.Index.StabilizedKernelAtlas
#lint- only unusedArguments simpNF synTaut

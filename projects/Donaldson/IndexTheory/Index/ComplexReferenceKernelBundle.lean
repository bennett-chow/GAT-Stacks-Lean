import IndexTheory.Index.ComplexKernelFrames
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Tactic.Linter

/-! Genuine local vector-bundle charts for a continuous split family.
The fibers are the literal operator kernels. Every transition is computed
from the actual fixed projection and the actual varying inverse. -/
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ComplexReferenceKernelBundle.Atlas
open Set Topology Bundle
variable {B E F V : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
variable (A : B → E →L[ℂ] F) (hA : Continuous A)
  (R : B → F →L[ℂ] E) (hR : ∀ b, (A b).comp (R b) = ContinuousLinearMap.id ℂ F)
  (e : ∀ b, V ≃L[ℂ] (A b).ker)

def baseSet (i : B) : Set B := A ⁻¹' ComplexKernelFrames.domain (A i) (R i) (hR i)

include hA in
theorem isOpen_baseSet (i : B) : IsOpen (baseSet A R hR i) :=
  (ComplexKernelFrames.isOpen_domain _ _ _).preimage hA

omit [TopologicalSpace B] [CompleteSpace E] in
theorem center_mem_baseSet (i : B) : i ∈ baseSet A R hR i :=
  ComplexKernelFrames.center_mem_domain _ _ _

def coordinate (i : B) : E →L[ℂ] V :=
  (e i).symm.toContinuousLinearMap.comp (ComplexKernelFrames.kernelProjection (A i) (R i) (hR i))

def frame (i b : B) : V →L[ℂ] E :=
  (ComplexKernelFrames.frame (A i) (R i) (hR i) (A b)).comp (e i).toContinuousLinearMap

omit [TopologicalSpace B] [CompleteSpace E] in
theorem frame_kernel {i b : B} (hb : b ∈ baseSet A R hR i) (v : V) :
    A b (frame A R hR e i b v) = 0 :=
  ComplexKernelFrames.frame_kernel _ _ _ hb (e i v)

omit [TopologicalSpace B] [CompleteSpace E] in
theorem coordinate_frame {i b : B} (hb : b ∈ baseSet A R hR i) (v : V) :
    coordinate A R hR e i (frame A R hR e i b v) = v := by
  change (e i).symm (ComplexKernelFrames.kernelProjection _ _ _
    (ComplexKernelFrames.frame _ _ _ _ (e i v))) = v
  rw [ComplexKernelFrames.projection_frame _ _ _ hb, ContinuousLinearEquiv.symm_apply_apply]

omit [TopologicalSpace B] [CompleteSpace E] in
theorem frame_coordinate {i b : B} (hb : b ∈ baseSet A R hR i) (x : (A b).ker) :
    frame A R hR e i b (coordinate A R hR e i x) = x := by
  change ComplexKernelFrames.frame _ _ _ _
    (e i ((e i).symm (ComplexKernelFrames.kernelProjection _ _ _ x))) = x
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ComplexKernelFrames.frame_projection _ _ _ hb x

include hA in
theorem continuousOn_frame (i : B) : ContinuousOn (frame A R hR e i) (baseSet A R hR i) := by
  exact ((ComplexKernelFrames.continuousOn_frame (A i) (R i) (hR i)).comp hA.continuousOn
    (fun _ hb => hb)).clm_comp continuousOn_const

/-- The genuine transition cocycle on a common finite-dimensional model. -/
def core : VectorBundleCore ℂ B V B where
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
  change coordinate A R hR e i (ComplexKernelFrames.frame (A z.1) (R z.1) (hR z.1)
    (A z.1) (e z.1 z.2)) = _
  rw [ComplexKernelFrames.frame_center]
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

/-- Actual complex equivalence realizing each overlap coordinate change. -/
def transition {i j b : B} (hi : b ∈ baseSet A R hR i)
    (hj : b ∈ baseSet A R hR j) : V ≃L[ℂ] V :=
  (((e i).trans (ComplexKernelFrames.kernelEquiv (A i) (R i) (hR i) hi)).trans
    (ComplexKernelFrames.kernelEquiv (A j) (R j) (hR j) hj).symm).trans (e j).symm

theorem transition_eq {i j b : B} (hi : b ∈ baseSet A R hR i)
    (hj : b ∈ baseSet A R hR j) :
    (transition A R hR e hi hj).toContinuousLinearMap = (core A hA R hR e).coordChange i j b := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- These are the actual bundle's coordinate changes; their underlying real
maps have positive determinant on every complete overlap. -/
theorem coordinate_change_det_pos {i j b : B} (hi : b ∈ baseSet A R hR i)
    (hj : b ∈ baseSet A R hR j) :
    0 < (((core A hA R hR e).coordChange i j b).restrictScalars ℝ).toLinearMap.det := by
  rw [← transition_eq A hA R hR e hi hj]
  exact ComplexReferenceOrientation.det_realification_pos _

end IndexTheory.Index.ComplexReferenceKernelBundle.Atlas
namespace IndexTheory.Index.ComplexReferenceKernelBundle
open Set Topology Bundle
variable {EC FC B : Type*} [NormedAddCommGroup EC] [NormedSpace ℂ EC]
  [NormedAddCommGroup FC] [NormedSpace ℂ FC]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
/-- A genuine COMPLEX reference kernel bundle on the original coefficient
set, with one whole-total-space homeomorphism preserving actual fibers and
positive real determinant of every actual coordinate overlap. -/
theorem exists_of_complex_affine_family
    (V : B →L[ℝ] (EC →L[ℂ] FC)) (D₀ : EC →L[ℂ] FC) (A : B → EC →L[ℂ] FC)
    (hA : ∀ b, A b = D₀ + V b) (hf : ∀ b, (A b).IsFredholm)
    (hE : CompleteSpace EC) (ind : ℤ) (hi : ∀ b, (A b).toLinearMap.index = ind)
    (K : Set B) (hK : IsCompact K) :
    ∃ U : Submodule ℂ FC, FiniteDimensional ℂ U ∧
      ∃ n : ℕ, ∃ Z : VectorBundleCore ℂ K (Fin n → ℂ) K,
        ∃ e : Z.TotalSpace ≃ₜ Atlas.ActualTotal
          (fun b : K => FiniteComplexStabilizer.complexAugmented U (A b.val)),
          ∃ φ : ∀ b : K, (Fin n → ℂ) ≃L[ℂ]
            (FiniteComplexStabilizer.complexAugmented U (A b.val)).ker,
          (∀ b v, (e ⟨b,v⟩).val.2 = (φ b v : EC × U)) ∧
          (∀ z, (e z).val.1 = z.1) ∧
          (∀ b : K, (n : ℤ) = (A b.val).toLinearMap.index + Module.finrank ℂ U) ∧
          (∀ i j b, b ∈ Z.baseSet i ∩ Z.baseSet j →
            0 < ((Z.coordChange i j b).restrictScalars ℝ).toLinearMap.det) := by
  classical
  let : CompleteSpace EC := hE
  obtain ⟨U,hU,hall⟩ := ComplexRightInverse.exists_of_complex_affine_family V D₀ A hA hf hE K hK
  let : FiniteDimensional ℂ U := hU
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  let T : K → EC × U →L[ℂ] FC := fun b => FiniteComplexStabilizer.complexAugmented U (A b.val)
  have hAc : Continuous A := (continuous_const.add V.continuous).congr (fun b => (hA b).symm)
  have hT : Continuous T := by
    change Continuous (fun b : K => (A b.val).comp (ContinuousLinearMap.fst ℂ EC U) +
      U.subtypeL.comp (ContinuousLinearMap.snd ℂ EC U))
    exact ((hAc.comp continuous_subtype_val).clm_comp continuous_const).add continuous_const
  have hs (b : K) : ∃ R : FC →L[ℂ] EC × U, (T b).comp R = ContinuousLinearMap.id ℂ FC := by
    obtain ⟨⟨R,hR,_⟩,_,_⟩ := hall b.val b.property
    exact ⟨R,hR⟩
  let R : K → FC →L[ℂ] EC × U := fun b => (hs b).choose
  have hR (b : K) : (T b).comp (R b) = ContinuousLinearMap.id ℂ FC := (hs b).choose_spec
  let : ∀ b : K, FiniteDimensional ℂ (T b).ker := fun b => (hall b.val b.property).2.1
  have hd (b : K) : (Module.finrank ℂ (T b).ker : ℤ) = ind + Module.finrank ℂ U := by
    rw [← hi b.val]
    exact (hall b.val b.property).2.2
  let n := (ind + Module.finrank ℂ U).toNat
  have hn (b : K) : n = Module.finrank ℂ (T b).ker := by
    dsimp [n]
    rw [← hd b]
    exact Int.toNat_natCast _
  let φ : ∀ b : K, (Fin n → ℂ) ≃L[ℂ] (T b).ker := fun b =>
    ContinuousLinearEquiv.ofFinrankEq ((Module.finrank_fin_fun ℂ).trans (hn b))
  refine ⟨U,hU,n,Atlas.core T hT R hR φ,Atlas.totalHomeomorph T hT R hR φ,φ,?_,?_,?_,?_⟩
  · exact Atlas.totalHomeomorph_fiber T hT R hR φ
  · exact Atlas.totalHomeomorph_base T hT R hR φ
  · intro b
    rw [hn b]
    exact (hall b.val b.property).2.2
  · intro i j b hb
    exact Atlas.coordinate_change_det_pos T hT R hR φ hb.1 hb.2
end IndexTheory.Index.ComplexReferenceKernelBundle
#lint- only unusedArguments simpNF synTaut

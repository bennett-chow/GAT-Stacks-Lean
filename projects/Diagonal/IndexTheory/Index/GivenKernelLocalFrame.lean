import IndexTheory.Index.GivenKernelOrientationCoordinates
import Mathlib.Tactic.Linter

/-! Recover actual continuous local kernel frames from any given whole-space
kernel bundle identification. The arbitrary fiber identifications need not
be continuous; the bundle topology supplies the compensating transitions. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.GivenKernelLocalFrame
open Set Topology Bundle
variable {B E F V ι : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (A : B → E →L[ℝ] F) (Z : VectorBundleCore ℝ B V ι)
  (e : ∀ b, V ≃L[ℝ] (A b).ker)

def frame (i : ι) (x : Z.baseSet i) : V ≃L[ℝ] (A x.val).ker :=
  (KernelOrientationCover.changeEquiv Z i (Z.indexAt x.val) x.val).trans (e x.val)

omit [FiniteDimensional ℝ V] in
theorem frame_coe (H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
    (he : ∀ b v, (H ⟨b,v⟩).val.2 = (e b v : E))
    (i : ι) (x : Z.baseSet i) (v : V) :
    (frame A Z e i x v : E) =
      (H ((Z.localTriv i).toOpenPartialHomeomorph.symm (x.val,v))).val.2 := by
  rw [VectorBundleCore.localTriv_symm_fst,he]
  change (e x.val (KernelOrientationCover.changeEquiv Z i (Z.indexAt x.val) x.val v) : E) = _
  rw [KernelOrientationCover.change_apply Z i _ _ ⟨x.property,Z.mem_baseSet_at x.val⟩]

/-- Operator-norm continuity of the actual frame follows from the whole-space
homeomorphism and finite dimensionality of its genuine bundle model. -/
theorem continuous_frame (H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
    (he : ∀ b v, (H ⟨b,v⟩).val.2 = (e b v : E)) (i : ι) :
    Continuous (fun x : Z.baseSet i =>
      (A x.val).ker.subtypeL.comp (frame A Z e i x).toContinuousLinearMap) := by
  apply continuous_clm_apply.mpr
  intro v
  have hc : Continuous (fun x : Z.baseSet i =>
      (Z.localTriv i).toOpenPartialHomeomorph.symm (x.val,v)) :=
    (Z.localTriv i).toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const)
      (fun x => (Z.mem_localTriv_target i (x.val,v)).mpr x.property)
  have hh := continuous_subtype_val.comp (H.continuous.comp hc)
  change Continuous (fun x : Z.baseSet i => (frame A Z e i x v : E))
  simp only [frame_coe A Z e H he]
  exact hh.snd

end IndexTheory.Index.GivenKernelLocalFrame
#lint- only unusedArguments simpNF checkType synTaut

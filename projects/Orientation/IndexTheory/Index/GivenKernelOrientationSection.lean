import IndexTheory.Index.KernelOrientationCover
import IndexTheory.Index.StabilizedKernelAtlas
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.GivenKernelOrientationSection
open Set Topology Bundle Module
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

/-- A continuous finite-model automorphism carries a fixed orientation ray
continuously. The determinant argument also covers the zero-dimensional model. -/
theorem fixed_ray_continuous {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (hdim : finrank ℝ V = n) (T : X → V ≃L[ℝ] V)
    (hT : Continuous (fun x => (T x).toContinuousLinearMap))
    (o : Orientation ℝ V (Fin n)) :
    Continuous (fun x => Orientation.map (Fin n) (T x).toLinearEquiv o) := by
  have hd : Continuous (fun x => (T x).toContinuousLinearMap.det) :=
    ContinuousLinearMap.continuous_det.comp hT
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases lt_or_gt_of_ne ((T x).toLinearEquiv.isUnit_det'.ne_zero) with hn | hp
  · have he : ∀ᶠ y in 𝓝 x, Orientation.map (Fin n) (T y).toLinearEquiv o = -o := by
      filter_upwards [hd.continuousAt.eventually_lt_const hn] with y hy
      exact (o.map_eq_neg_iff_det_neg (T y).toLinearEquiv (by simpa using hdim.symm)).mpr hy
    exact continuousAt_const.congr_of_eventuallyEq he
  · have he : ∀ᶠ y in 𝓝 x, Orientation.map (Fin n) (T y).toLinearEquiv o = o := by
      filter_upwards [hd.continuousAt.eventually_const_lt hp] with y hy
      exact (o.map_eq_iff_det_pos (T y).toLinearEquiv (by simpa using hdim.symm)).mpr hy
    exact continuousAt_const.congr_of_eventuallyEq he

variable {B E F V ι : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (A : B → E →L[ℝ] F) (Z : VectorBundleCore ℝ B V ι)
  (e : ∀ b, V ≃L[ℝ] (A b).ker) {n : ℕ} (hdim : finrank ℝ V = n)

/-- The field in the orientation cover of the supplied core. This definition
does not replace the core and does not assume the arbitrary fiber maps continuous. -/
def sectionRay (o : ∀ b, Orientation ℝ (A b).ker (Fin n)) :
    B → (KernelOrientationCover.core Z hdim).TotalSpace :=
  fun b => ⟨b, Orientation.map (Fin n) (e b).symm.toLinearEquiv (o b)⟩

theorem sectionRay_proj (o : ∀ b, Orientation ℝ (A b).ker (Fin n)) (b : B) :
    (KernelOrientationCover.core Z hdim).proj (sectionRay A Z e hdim o b) = b := rfl

/-- An orientation field along a base map, inside the SAME given cover.
No field away from the image of the base map is required. -/
def alongSection {X : Type*} (f : X → B)
    (o : ∀ x, Orientation ℝ (A (f x)).ker (Fin n)) :
    X → (KernelOrientationCover.core Z hdim).TotalSpace :=
  fun x => ⟨f x, Orientation.map (Fin n) (e (f x)).symm.toLinearEquiv (o x)⟩

theorem alongSection_proj {X : Type*} (f : X → B)
    (o : ∀ x, Orientation ℝ (A (f x)).ker (Fin n)) (x : X) :
    (KernelOrientationCover.core Z hdim).proj (alongSection A Z e hdim f o x) = f x := rfl

omit [FiniteDimensional ℝ V] in
/-- The exact whole-space identification determines its inverse on every
actual kernel vector, with the original ambient representative retained. -/
theorem inverse_fiber
    (H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
    (hbase : ∀ z, (H z).val.1 = z.1)
    (he : ∀ b v, (H ⟨b,v⟩).val.2 = (e b v : E))
    (b : B) (k : (A b).ker) :
    H.symm ⟨(b,(k : E)),k.property⟩ = ⟨b,(e b).symm k⟩ := by
  apply H.injective
  rw [H.apply_symm_apply]
  apply Subtype.ext
  apply Prod.ext
  · exact (hbase ⟨b,(e b).symm k⟩).symm
  · rw [he, ContinuousLinearEquiv.apply_symm_apply]

/-- A continuous actual ambient local frame supplies continuity in the
orientation cover of ANY given exact whole-kernel bundle witness. Evaluation
continuity is upgraded to operator-norm continuity on the finite model. -/
theorem continuousAt_along_of_frame
    (H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
    (hbase : ∀ z, (H z).val.1 = z.1)
    (he : ∀ b v, (H ⟨b,v⟩).val.2 = (e b v : E))
    {X : Type*} [TopologicalSpace X] (f : X → B) (hf : Continuous f) (x₀ : X)
    (k : ∀ x : X, V ≃L[ℝ] (A (f x)).ker)
    (hk : Continuous (fun x => (A (f x)).ker.subtypeL.comp (k x).toContinuousLinearMap))
    (o : ∀ x, Orientation ℝ (A (f x)).ker (Fin n)) (o₀ : Orientation ℝ V (Fin n))
    (ho : ∀ x, o x = Orientation.map (Fin n) (k x).toLinearEquiv o₀) :
    ContinuousAt (alongSection A Z e hdim f o) x₀ := by
  let i := Z.indexAt (f x₀)
  let J := f ⁻¹' Z.baseSet i
  have hj : IsOpen J := (Z.isOpen_baseSet i).preimage hf
  have hx : x₀ ∈ J := Z.mem_baseSet_at (f x₀)
  let T (x : J) : V ≃L[ℝ] V :=
    ((k x.val).trans (e (f x.val)).symm).trans
      (KernelOrientationCover.changeEquiv Z (Z.indexAt (f x.val)) i (f x.val))
  have ht : Continuous (fun x : J => (T x).toContinuousLinearMap) := by
    apply continuous_clm_apply.mpr
    intro v
    let q (x : J) : StabilizedKernelAtlas.ActualTotal A :=
      ⟨(f x.val,(k x.val v : E)),(k x.val v).property⟩
    have hq : Continuous q :=
      ((hf.comp continuous_subtype_val).prodMk
        ((hk.comp continuous_subtype_val).clm_apply continuous_const)).subtype_mk _
    have hH : Continuous (fun x : J => H.symm (q x)) := H.symm.continuous.comp hq
    have hm (x : J) : H.symm (q x) ∈ (Z.localTriv i).source := by
      rw [inverse_fiber A Z e H hbase he]
      exact x.property
    have hc : Continuous (fun x : J => Z.localTriv i (H.symm (q x))) :=
      (Z.localTriv i).continuousOn.comp_continuous hH hm
    have heq : (fun x : J => T x v) = fun x : J => (Z.localTriv i (H.symm (q x))).2 := by
      funext x
      rw [inverse_fiber A Z e H hbase he]
      change KernelOrientationCover.changeEquiv Z (Z.indexAt (f x.val)) i (f x.val)
        ((e (f x.val)).symm (k x.val v)) = _
      rw [KernelOrientationCover.change_apply Z _ _ _ ⟨Z.mem_baseSet_at _,x.property⟩]
      rfl
    change Continuous (fun x : J => T x v)
    rw [heq]
    exact hc.snd
  have hto : Continuous (fun x : J => Orientation.map (Fin n) (T x).toLinearEquiv o₀) :=
    fixed_ray_continuous hdim T ht o₀
  let C := KernelOrientationCover.core Z hdim
  have heq : (fun x : J => C.localTriv i (alongSection A Z e hdim f o x.val)) =
      fun x : J => (f x.val,Orientation.map (Fin n) (T x).toLinearEquiv o₀) := by
    funext x
    apply Prod.ext
    · rfl
    · change Orientation.map (Fin n)
        (KernelOrientationCover.changeEquiv Z (Z.indexAt (f x.val)) i (f x.val)).toLinearEquiv
          (Orientation.map (Fin n) (e (f x.val)).symm.toLinearEquiv (o x.val)) = _
      rw [ho x.val]
      change ((Orientation.map (Fin n) (k x.val).toLinearEquiv).trans
        ((Orientation.map (Fin n) (e (f x.val)).symm.toLinearEquiv).trans
          (Orientation.map (Fin n)
            (KernelOrientationCover.changeEquiv Z (Z.indexAt (f x.val)) i (f x.val)).toLinearEquiv))) o₀ = _
      rw [StableOrientationChoice.orientation_map_trans, StableOrientationChoice.orientation_map_trans]
      rfl
  have hc : ContinuousAt
      (fun x : J => alongSection A Z e hdim f o x.val) ⟨x₀,hx⟩ := by
    have hn : (fun x : J => alongSection A Z e hdim f o x.val) ⁻¹'
        (C.localTriv i).source ∈ 𝓝 (⟨x₀,hx⟩ : J) :=
      Filter.Eventually.of_forall (fun x : J => x.property)
    apply ((C.localTriv i).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hn).mpr
    change ContinuousAt (fun x : J => C.localTriv i (alongSection A Z e hdim f o x.val)) _
    rw [heq]
    exact ((hf.comp continuous_subtype_val).prodMk hto).continuousAt
  have hc' : ContinuousAt
      ((alongSection A Z e hdim f o) ∘ (Subtype.val : J → X)) ⟨x₀,hx⟩ := hc
  exact hj.isOpenEmbedding_subtypeVal.continuousAt_iff.mp hc'

/-- The global-field specialization retains the supplied core and exact
whole-space homeomorphism. -/
theorem continuousAt_of_frame
    (H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
    (hbase : ∀ z, (H z).val.1 = z.1)
    (he : ∀ b v, (H ⟨b,v⟩).val.2 = (e b v : E))
    {X : Type*} [TopologicalSpace X] (f : X → B) (hf : Continuous f) (x₀ : X)
    (k : ∀ x : X, V ≃L[ℝ] (A (f x)).ker)
    (hk : Continuous (fun x => (A (f x)).ker.subtypeL.comp (k x).toContinuousLinearMap))
    (o : ∀ b, Orientation ℝ (A b).ker (Fin n)) (o₀ : Orientation ℝ V (Fin n))
    (ho : ∀ x, o (f x) = Orientation.map (Fin n) (k x).toLinearEquiv o₀) :
    ContinuousAt (sectionRay A Z e hdim o ∘ f) x₀ :=
  continuousAt_along_of_frame A Z e hdim H hbase he f hf x₀ k hk (fun x => o (f x)) o₀ ho

end IndexTheory.Index.GivenKernelOrientationSection
#lint- only unusedArguments simpNF checkType synTaut

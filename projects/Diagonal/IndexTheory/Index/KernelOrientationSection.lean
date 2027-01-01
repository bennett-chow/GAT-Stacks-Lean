import IndexTheory.Index.KernelOrientationCover
import IndexTheory.Index.StabilizedKernelAtlas
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.KernelOrientationSection
open Set Topology Bundle Module
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
private theorem fixed_ray_continuous {X V : Type*} [TopologicalSpace X]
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

private theorem of_open_subtype {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X → Y) (J : Set X) (hj : IsOpen J) (x₀ : X) (hx : x₀ ∈ J)
    (h : ContinuousAt (fun x : J => g x.val) ⟨x₀,hx⟩) : ContinuousAt g x₀ :=
  hj.isOpenEmbedding_subtypeVal.continuousAt_iff.mp h

variable {B E F V : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (A : B → E →L[ℝ] F) (hA : Continuous A)
  (R : B → F →L[ℝ] E) (hR : ∀ b, (A b).comp (R b) = ContinuousLinearMap.id ℝ F)
  (e : ∀ b, V ≃L[ℝ] (A b).ker) {n : ℕ} (hdim : finrank ℝ V = n)


/-- The actual orientation field represented in the genuine kernel atlas.
No continuity is built into this definition. -/
def orientationSection (o : ∀ b, Orientation ℝ (A b).ker (Fin n)) :
    B → (KernelOrientationCover.core (StabilizedKernelAtlas.core A hA R hR e) hdim).TotalSpace :=
  fun b => ⟨b,Orientation.map (Fin n) (e b).symm.toLinearEquiv (o b)⟩


theorem orientationSection_proj (o : ∀ b, Orientation ℝ (A b).ker (Fin n)) (b : B) :
    (KernelOrientationCover.core (StabilizedKernelAtlas.core A hA R hR e) hdim).proj
      (orientationSection A hA R hR e hdim o b) = b := rfl


omit [FiniteDimensional ℝ V] in
def chartKernel (i b : B) (hb : b ∈ StabilizedKernelAtlas.baseSet A R hR i) :
    V ≃L[ℝ] (A b).ker :=
  (e i).trans (SplitKernelFamily.kernelEquiv (A i) (R i) (hR i) hb)


omit [FiniteDimensional ℝ V] in
theorem chart_change (i b : B) (hb : b ∈ StabilizedKernelAtlas.baseSet A R hR i) :
    KernelOrientationCover.changeEquiv (StabilizedKernelAtlas.core A hA R hR e) b i b =
      (e b).trans (chartKernel A R hR e i b hb).symm := by
  apply ContinuousLinearEquiv.ext
  funext v
  rw [KernelOrientationCover.change_apply _ b i b
    ⟨StabilizedKernelAtlas.center_mem_baseSet A R hR b,hb⟩]
  change StabilizedKernelAtlas.coordinate A R hR e i
    (SplitKernelFamily.frame (A b) (R b) (hR b) (A b) (e b v)) = _
  rw [SplitKernelFamily.frame_center]
  rfl


theorem local_coordinate (o : ∀ b, Orientation ℝ (A b).ker (Fin n))
    (i b : B) (hb : b ∈ StabilizedKernelAtlas.baseSet A R hR i) :
    (((KernelOrientationCover.core (StabilizedKernelAtlas.core A hA R hR e) hdim).localTriv i)
      (orientationSection A hA R hR e hdim o b)).2 =
      Orientation.map (Fin n) (chartKernel A R hR e i b hb).symm.toLinearEquiv (o b) := by
  change Orientation.map (Fin n)
    (KernelOrientationCover.changeEquiv (StabilizedKernelAtlas.core A hA R hR e) b i b).toLinearEquiv
      (Orientation.map (Fin n) (e b).symm.toLinearEquiv (o b)) = _
  rw [chart_change A hA R hR e i b hb]
  change ((Orientation.map (Fin n) (e b).symm.toLinearEquiv).trans
    (Orientation.map (Fin n) ((e b).trans (chartKernel A R hR e i b hb).symm).toLinearEquiv)) (o b) = _
  rw [StableOrientationChoice.orientation_map_trans]
  congr 2
  ext v
  simp


/-- A continuous original ambient local kernel frame and a constant ray
give continuity in the ACTUAL orientation cover, rather than only a
fiberwise formula. The local parametrization need only be continuous. -/
theorem continuousAt_of_frame {X : Type*} [TopologicalSpace X]
    (f : X → B) (hf : Continuous f) (x₀ : X)
    (k : ∀ x : X, V ≃L[ℝ] (A (f x)).ker)
    (hk : Continuous (fun x => (A (f x)).ker.subtypeL.comp (k x).toContinuousLinearMap))
    (o : ∀ b, Orientation ℝ (A b).ker (Fin n)) (o₀ : Orientation ℝ V (Fin n))
    (ho : ∀ x, o (f x) = Orientation.map (Fin n) (k x).toLinearEquiv o₀) :
    ContinuousAt (orientationSection A hA R hR e hdim o ∘ f) x₀ := by
  let i := f x₀
  let J := f ⁻¹' StabilizedKernelAtlas.baseSet A R hR i
  have hj : IsOpen J := (StabilizedKernelAtlas.isOpen_baseSet A hA R hR i).preimage hf
  have hx : x₀ ∈ J := StabilizedKernelAtlas.center_mem_baseSet A R hR i
  let T (x : J) : V ≃L[ℝ] V :=
    (k x.val).trans (chartKernel A R hR e i (f x.val) x.property).symm
  have ht : Continuous (fun x : J => (T x).toContinuousLinearMap) := by
    have he : (fun x : J => (T x).toContinuousLinearMap) =
        fun x : J => (StabilizedKernelAtlas.coordinate A R hR e i).comp
          ((A (f x.val)).ker.subtypeL.comp (k x.val).toContinuousLinearMap) := by
      funext x
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [he]
    exact continuous_const.clm_comp (hk.comp continuous_subtype_val)
  have hto : Continuous (fun x : J => Orientation.map (Fin n) (T x).toLinearEquiv o₀) :=
    fixed_ray_continuous hdim T ht o₀
  let C := KernelOrientationCover.core (StabilizedKernelAtlas.core A hA R hR e) hdim
  have heq : (fun x : J => C.localTriv i (orientationSection A hA R hR e hdim o (f x.val))) =
      fun x : J => (f x.val,Orientation.map (Fin n) (T x).toLinearEquiv o₀) := by
    funext x
    apply Prod.ext
    · rfl
    · rw [local_coordinate A hA R hR e hdim o i (f x.val) x.property,ho x.val]
      change ((Orientation.map (Fin n) (k x.val).toLinearEquiv).trans
        (Orientation.map (Fin n) (chartKernel A R hR e i (f x.val) x.property).symm.toLinearEquiv)) o₀ = _
      rw [StableOrientationChoice.orientation_map_trans]
      rfl
  have hc : ContinuousAt
      (fun x : J => orientationSection A hA R hR e hdim o (f x.val)) ⟨x₀,hx⟩ := by
    have hn : (fun x : J => orientationSection A hA R hR e hdim o (f x.val)) ⁻¹'
        (C.localTriv i).source ∈ 𝓝 (⟨x₀,hx⟩ : J) :=
      Filter.Eventually.of_forall (fun x : J => x.property)
    apply ((C.localTriv i).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hn).mpr
    change ContinuousAt (fun x : J => C.localTriv i (orientationSection A hA R hR e hdim o (f x.val))) _
    rw [heq]
    exact ((hf.comp continuous_subtype_val).prodMk hto).continuousAt
  exact of_open_subtype (orientationSection A hA R hR e hdim o ∘ f) J hj x₀ hx hc
end IndexTheory.Index.KernelOrientationSection
#lint- only unusedArguments simpNF synTaut

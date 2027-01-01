import IndexTheory.Index.GivenKernelOrientationSection
import Mathlib.Tactic.Linter

/-! Recover continuous orientation coordinates in a genuine ambient kernel
frame from a continuous section of the supplied orientation cover. The
whole-space homeomorphism binds the frame to the original bundle topology. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.GivenKernelOrientationCoordinates
open Set Topology Bundle Module
open GivenKernelOrientationSection
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {B E F V ι : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (A : B → E →L[ℝ] F) (Z : VectorBundleCore ℝ B V ι)
  (e : ∀ b, V ≃L[ℝ] (A b).ker)
  (H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
  (hbase : ∀ z, (H z).val.1 = z.1)
  (he : ∀ b v, (H ⟨b,v⟩).val.2 = (e b v : E))
  {X : Type*} [TopologicalSpace X] (f : X → B) (hf : Continuous f)
  (k : ∀ x : X, V ≃L[ℝ] (A (f x)).ker)
  (hk : Continuous (fun x => (A (f x)).ker.subtypeL.comp (k x).toContinuousLinearMap))

/-- The actual frame expressed in any valid chart of the given core. -/
def frameCoordinates (i : ι) (x : f ⁻¹' Z.baseSet i) : V ≃L[ℝ] V :=
  ((k x.val).trans (e (f x.val)).symm).trans
    (KernelOrientationCover.changeEquiv Z (Z.indexAt (f x.val)) i (f x.val))

include H hbase he hf hk

theorem continuous_frameCoordinates (i : ι) :
    Continuous (fun x : f ⁻¹' Z.baseSet i =>
      (frameCoordinates A Z e f k i x).toContinuousLinearMap) := by
  apply continuous_clm_apply.mpr
  intro v
  let q (x : f ⁻¹' Z.baseSet i) : StabilizedKernelAtlas.ActualTotal A :=
    ⟨(f x.val,(k x.val v : E)),(k x.val v).property⟩
  have hq : Continuous q :=
    ((hf.comp continuous_subtype_val).prodMk
      ((hk.comp continuous_subtype_val).clm_apply continuous_const)).subtype_mk _
  have hH : Continuous (fun x : f ⁻¹' Z.baseSet i => H.symm (q x)) :=
    H.symm.continuous.comp hq
  have hm (x : f ⁻¹' Z.baseSet i) : H.symm (q x) ∈ (Z.localTriv i).source := by
    rw [inverse_fiber A Z e H hbase he]
    exact x.property
  have hc := (Z.localTriv i).continuousOn.comp_continuous hH hm
  have heq : (fun x : f ⁻¹' Z.baseSet i => frameCoordinates A Z e f k i x v) =
      fun x => (Z.localTriv i (H.symm (q x))).2 := by
    funext x
    rw [inverse_fiber A Z e H hbase he]
    change KernelOrientationCover.changeEquiv Z (Z.indexAt (f x.val)) i (f x.val)
      ((e (f x.val)).symm (k x.val v)) = _
    rw [KernelOrientationCover.change_apply Z _ _ _
      ⟨Z.mem_baseSet_at _,x.property⟩]
    rfl
  change Continuous (fun x : f ⁻¹' Z.baseSet i => frameCoordinates A Z e f k i x v)
  rw [heq]
  exact hc.snd

theorem continuous_inverse_frameCoordinates (i : ι) :
    Continuous (fun x : f ⁻¹' Z.baseSet i =>
      (frameCoordinates A Z e f k i x).symm.toContinuousLinearMap) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hi : ContinuousAt
      (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V)
      (frameCoordinates A Z e f k i x).toContinuousLinearMap :=
    (_root_.contDiffAt_map_inverse (n := 1)
      (frameCoordinates A Z e f k i x)).continuousAt
  have ht : ContinuousAt (fun y : f ⁻¹' Z.baseSet i =>
      (frameCoordinates A Z e f k i y).toContinuousLinearMap) x :=
    (continuous_frameCoordinates A Z e H hbase he f hf k hk i).continuousAt
  have hc := hi.comp_of_eq ht rfl
  change ContinuousAt (fun y : f ⁻¹' Z.baseSet i =>
    (frameCoordinates A Z e f k i y).toContinuousLinearMap.inverse) x at hc
  simpa only [ContinuousLinearMap.inverse_equiv] using hc

/-- The orientation in an actual continuous kernel frame varies continuously
whenever the original orientation-cover section does. No continuity of the
arbitrary supplied fiber identifications is assumed. -/
theorem continuous_coordinates {n : ℕ} (hdim : finrank ℝ V = n)
    (o : ∀ x, Orientation ℝ (A (f x)).ker (Fin n))
    (ho : Continuous (alongSection A Z e hdim f o)) :
    Continuous (fun x => Orientation.map (Fin n) (k x).symm.toLinearEquiv (o x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x₀
  let i := Z.indexAt (f x₀)
  let J := f ⁻¹' Z.baseSet i
  have hj : IsOpen J := (Z.isOpen_baseSet i).preimage hf
  have hx : x₀ ∈ J := Z.mem_baseSet_at (f x₀)
  let C := KernelOrientationCover.core Z hdim
  have hs : Continuous (fun x : J => C.localTriv i (alongSection A Z e hdim f o x.val)) :=
    (C.localTriv i).continuousOn.comp_continuous (ho.comp continuous_subtype_val)
      (fun x => x.property)
  have ht := DifferentialGeometry.VectorBundle.continuous_orientation_transport hdim
    (fun x : J => (frameCoordinates A Z e f k i x).symm)
    (continuous_inverse_frameCoordinates A Z e H hbase he f hf k hk i)
  have hc := ht.comp (continuous_id.prodMk hs.snd)
  have heq : (fun x : J =>
      Orientation.map (Fin n) (frameCoordinates A Z e f k i x).symm.toLinearEquiv
        (C.localTriv i (alongSection A Z e hdim f o x.val)).2) =
      fun x : J => Orientation.map (Fin n) (k x.val).symm.toLinearEquiv (o x.val) := by
    funext x
    change ((Orientation.map (Fin n) (e (f x.val)).symm.toLinearEquiv).trans
      ((Orientation.map (Fin n)
        (KernelOrientationCover.changeEquiv Z (Z.indexAt (f x.val)) i (f x.val)).toLinearEquiv).trans
          (Orientation.map (Fin n)
            (frameCoordinates A Z e f k i x).symm.toLinearEquiv))) (o x.val) = _
    rw [StableOrientationChoice.orientation_map_trans, StableOrientationChoice.orientation_map_trans]
    congr 2
    apply LinearEquiv.ext
    intro v
    change (k x.val).symm ((e (f x.val))
      ((KernelOrientationCover.changeEquiv Z (Z.indexAt (f x.val)) i (f x.val)).symm
        ((KernelOrientationCover.changeEquiv Z (Z.indexAt (f x.val)) i (f x.val))
          ((e (f x.val)).symm v)))) = (k x.val).symm v
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  change Continuous (fun x : J =>
    Orientation.map (Fin n) (frameCoordinates A Z e f k i x).symm.toLinearEquiv
      (C.localTriv i (alongSection A Z e hdim f o x.val)).2) at hc
  rw [heq] at hc
  have hc' : ContinuousAt
      ((fun x => Orientation.map (Fin n) (k x).symm.toLinearEquiv (o x)) ∘
        (Subtype.val : J → X)) ⟨x₀,hx⟩ := hc.continuousAt
  exact hj.isOpenEmbedding_subtypeVal.continuousAt_iff.mp hc'

/-- Continuous model rays give a continuous section in the same supplied
cover, using the actual ambient frame. -/
theorem continuous_along_of_coordinates {n : ℕ} (hdim : finrank ℝ V = n)
    (g : X → Orientation ℝ V (Fin n)) (hg : Continuous g) :
    Continuous (alongSection A Z e hdim f
      (fun x => Orientation.map (Fin n) (k x).toLinearEquiv (g x))) := by
  let : DiscreteTopology (Orientation ℝ V (Fin n)) := ⟨rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro x₀
  have hconst : ∀ᶠ x in 𝓝 x₀, g x = g x₀ :=
    hg.continuousAt.eventually_mem ((isOpen_discrete {g x₀}).mem_nhds rfl)
  have hc := continuousAt_along_of_frame A Z e hdim H hbase he f hf x₀ k hk
    (fun x => Orientation.map (Fin n) (k x).toLinearEquiv (g x₀)) (g x₀) (fun _ => rfl)
  apply hc.congr
  filter_upwards [hconst] with x hx
  simp only [alongSection, hx]

end IndexTheory.Index.GivenKernelOrientationCoordinates
#lint- only unusedArguments simpNF checkType synTaut

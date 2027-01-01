import IndexTheory.Index.GivenKernelLocalFrame
import Mathlib.Tactic.Linter

/-! Transfer a continuous original kernel-orientation field along actual
bounded kernel maps with a continuous ambient formula. Both bundle topologies
are bound by whole-space homeomorphisms, not pointwise identifications alone. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ContinuousKernelOrientationTransfer
open Set Topology Bundle
open GivenKernelOrientationSection GivenKernelOrientationCoordinates
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
variable {B X E F E' F' V ι ι' : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem continuous_transfer
    (A : B → E →L[ℝ] F) (ZA : VectorBundleCore ℝ B V ι)
    (eA : ∀ b, V ≃L[ℝ] (A b).ker)
    (HA : ZA.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
    (hAbase : ∀ z, (HA z).val.1 = z.1)
    (hAe : ∀ b v, (HA ⟨b,v⟩).val.2 = (eA b v : E))
    (C : X → E' →L[ℝ] F') (ZC : VectorBundleCore ℝ X V ι')
    (eC : ∀ x, V ≃L[ℝ] (C x).ker)
    (HC : ZC.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal C)
    (hCbase : ∀ z, (HC z).val.1 = z.1)
    (hCe : ∀ x v, (HC ⟨x,v⟩).val.2 = (eC x v : E'))
    {n : ℕ} (hdim : Module.finrank ℝ V = n)
    (f : X → B) (hf : Continuous f)
    (q : ∀ x, (A (f x)).ker ≃L[ℝ] (C x).ker)
    (J : X → E →L[ℝ] E') (hJ : Continuous J)
    (hq : ∀ x v, (q x v : E') = J x v.val)
    (o : ∀ x, Orientation ℝ (A (f x)).ker (Fin n))
    (ho : Continuous (alongSection A ZA eA hdim f o)) :
    Continuous (sectionRay C ZC eC hdim
      (fun x => Orientation.map (Fin n) (q x).toLinearEquiv (o x))) := by
  apply continuous_iff_continuousAt.mpr
  intro x₀
  let i := ZA.indexAt (f x₀)
  let U := f ⁻¹' ZA.baseSet i
  have hU : IsOpen U := (ZA.isOpen_baseSet i).preimage hf
  have hx₀ : x₀ ∈ U := ZA.mem_baseSet_at (f x₀)
  let ψ : U → ZA.baseSet i := fun x => ⟨f x.val,x.property⟩
  have hψ : Continuous ψ := (hf.comp continuous_subtype_val).subtype_mk _
  let k (x : U) : V ≃L[ℝ] (A (f x.val)).ker := GivenKernelLocalFrame.frame A ZA eA i (ψ x)
  have hk : Continuous (fun x : U => (A (f x.val)).ker.subtypeL.comp (k x).toContinuousLinearMap) :=
    (GivenKernelLocalFrame.continuous_frame A ZA eA HA hAe i).comp hψ
  let g (x : U) := Orientation.map (Fin n) (k x).symm.toLinearEquiv (o x.val)
  have hg : Continuous g := continuous_coordinates A ZA eA HA hAbase hAe
    (f ∘ Subtype.val) (hf.comp continuous_subtype_val) k hk hdim (fun x => o x.val)
    (ho.comp continuous_subtype_val)
  let kt (x : U) : V ≃L[ℝ] (C x.val).ker := (k x).trans (q x.val)
  have hkt : Continuous (fun x : U => (C x.val).ker.subtypeL.comp (kt x).toContinuousLinearMap) := by
    have heq : (fun x : U => (C x.val).ker.subtypeL.comp (kt x).toContinuousLinearMap) =
        fun x : U => (J x.val).comp ((A (f x.val)).ker.subtypeL.comp (k x).toContinuousLinearMap) := by
      funext x
      apply ContinuousLinearMap.ext
      intro v
      exact hq x.val (k x v)
    rw [heq]
    exact (hJ.comp continuous_subtype_val).clm_comp hk
  have ht := continuous_along_of_coordinates C ZC eC HC hCbase hCe
    (Subtype.val : U → X) continuous_subtype_val kt hkt hdim g hg
  have hval (x : U) : Orientation.map (Fin n) (kt x).toLinearEquiv (g x) =
      Orientation.map (Fin n) (q x.val).toLinearEquiv (o x.val) := by
    change ((Orientation.map (Fin n) (k x).symm.toLinearEquiv).trans
      (Orientation.map (Fin n) (kt x).toLinearEquiv)) (o x.val) = _
    rw [StableOrientationChoice.orientation_map_trans]
    congr 2
    apply LinearEquiv.ext
    intro v
    change q x.val (k x ((k x).symm v)) = q x.val v
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have heq : alongSection C ZC eC hdim (Subtype.val : U → X)
      (fun x => Orientation.map (Fin n) (kt x).toLinearEquiv (g x)) =
      (sectionRay C ZC eC hdim (fun x => Orientation.map (Fin n) (q x).toLinearEquiv (o x))) ∘ Subtype.val := by
    funext x
    simp only [alongSection,sectionRay,Function.comp_apply,hval]
  rw [heq] at ht
  exact hU.isOpenEmbedding_subtypeVal.continuousAt_iff.mp
    (ht.continuousAt (x := ⟨x₀,hx₀⟩))

end IndexTheory.Index.ContinuousKernelOrientationTransfer
#lint- only unusedArguments simpNF checkType synTaut

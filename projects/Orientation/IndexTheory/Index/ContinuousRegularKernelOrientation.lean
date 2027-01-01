import IndexTheory.Index.ContinuousRegularKernelOrientationLocal
import IndexTheory.Index.SplitKernelFamily
import Mathlib.Tactic.Linter

/-! Cancel a fixed finite stabilizer from a continuous orientation of the
actual augmented kernel bundle. Local right inverses and kernel frames are
constructed from operator-norm continuity. The result lives in the supplied
original regular-kernel orientation cover. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.ContinuousRegularKernelOrientation
open Set Topology Bundle Module
open GivenKernelOrientationSection
open StabilizedKernelOrientationCancellation
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {B E F W V S ιK ιS ιW : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [Fintype ιW]
  (A : B → E →L[ℝ] F) (J : B → W →L[ℝ] F)
  (hAt : Continuous A) (hJ : Continuous J)
  (hA : ∀ b, (A b).IsFredholm) (hreg : ∀ b, Function.Surjective (A b))
  (ZK : VectorBundleCore ℝ B V ιK) (eK : ∀ b, V ≃L[ℝ] (A b).ker)
  (HK : ZK.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
  (hKbase : ∀ z, (HK z).val.1 = z.1)
  (hKe : ∀ b v, (HK ⟨b,v⟩).val.2 = (eK b v : E))
  (ZS : VectorBundleCore ℝ B S ιS)
  (eS : ∀ b, S ≃L[ℝ] ((A b).coprod (J b)).ker)
  (HS : ZS.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
    (fun b => (A b).coprod (J b)))
  (hSbase : ∀ z, (HS z).val.1 = z.1)
  (hSe : ∀ b v, (HS ⟨b,v⟩).val.2 = (eS b v : E × W))
  {n m : ℕ} (hdimK : finrank ℝ V = n) (hdimS : finrank ℝ S = m)
  (bW : Basis ιW ℝ W) (bK : ∀ b, Basis (Fin n) ℝ (A b).ker)
  (σ : ιW ⊕ Fin n ≃ Fin m)

include hAt hJ HK hKbase hKe HS hSbase hSe

/-- The existing, choice-independent Fredholm cancellation is a continuous
orientation section in the SAME original kernel bundle. No local continuous
right inverse or frame is left as an input to this theorem. -/
theorem continuous_cancelled
    (o : ∀ b, Orientation ℝ ((A b).coprod (J b)).ker (Fin m))
    (ho : Continuous (sectionRay (fun b => (A b).coprod (J b)) ZS eS hdimS o)) :
    Continuous (sectionRay A ZK eK hdimK
      (fun b => RegularFredholmKernelOrientation.cancelledOrientation
        (A b) (hA b) (hreg b) (J b) bW (bK b) σ (o b))) := by
  let bV : Basis (Fin n) ℝ V :=
    (Module.finBasis ℝ V).reindex (finCongr hdimK)
  apply continuous_iff_continuousAt.mpr
  intro b₀
  let D := A b₀
  let R₀ := RegularFredholmKernelOrientation.rightInverse D (hA b₀)
  have hR₀ : D.comp R₀ = ContinuousLinearMap.id ℝ F :=
    RegularFredholmKernelOrientation.comp_rightInverse D (hA b₀) (hreg b₀)
  let U := A ⁻¹' SplitKernelFamily.domain D R₀ hR₀
  have hu : IsOpen U := (SplitKernelFamily.isOpen_domain D R₀ hR₀).preimage hAt
  have hb₀ : b₀ ∈ U := SplitKernelFamily.center_mem_domain D R₀ hR₀
  let T (b : U) : SplitKernelFamily.domain D R₀ hR₀ := ⟨A b.val,b.property⟩
  have hT : Continuous T := (hAt.comp continuous_subtype_val).subtype_mk _
  let R (b : U) := SplitKernelFamily.rightInverse D R₀ hR₀ (A b.val)
  have hR (b : U) : (A b.val).comp (R b) = ContinuousLinearMap.id ℝ F :=
    SplitKernelFamily.comp_rightInverse D R₀ hR₀ b.property
  have hRt : Continuous R :=
    (SplitKernelFamily.continuousOn_rightInverse D R₀ hR₀).domRestrict.comp hT
  let k (b : U) : V ≃L[ℝ] (A b.val).ker :=
    (eK b₀).trans (SplitKernelFamily.kernelEquiv D R₀ hR₀ b.property)
  have hk : Continuous (fun b : U =>
      (A b.val).ker.subtypeL.comp (k b).toContinuousLinearMap) := by
    have hf := (SplitKernelFamily.continuousOn_frame D R₀ hR₀).domRestrict.comp hT
    have hc := hf.clm_comp
      (continuous_const : Continuous (fun _ : U => (eK b₀).toContinuousLinearMap))
    convert hc using 1
    funext b
    apply ContinuousLinearMap.ext
    intro v
    rfl
  let c : S ≃L[ℝ] W × V :=
    (eS b₀).trans ((split D R₀ hR₀ (J b₀)).symm.trans
      ((ContinuousLinearEquiv.refl ℝ W).prodCongr (eK b₀).symm))
  have hc := ContinuousRegularKernelOrientationLocal.continuous_along_cancelled
    A J hA hreg ZK eK HK hKbase hKe ZS eS HS hSbase hSe hdimK hdimS bW bV bK σ
    (Subtype.val : U → B) continuous_subtype_val R hR hRt
    (hJ.comp continuous_subtype_val) k hk c (fun b : U => o b.val)
    (ho.comp continuous_subtype_val)
  have hc' : ContinuousAt
      ((sectionRay A ZK eK hdimK
        (fun b => RegularFredholmKernelOrientation.cancelledOrientation
          (A b) (hA b) (hreg b) (J b) bW (bK b) σ (o b))) ∘
          (Subtype.val : U → B)) ⟨b₀,hb₀⟩ := hc.continuousAt
  exact hu.isOpenEmbedding_subtypeVal.continuousAt_iff.mp hc'

end IndexTheory.Index.ContinuousRegularKernelOrientation
#lint- only unusedArguments simpNF checkType synTaut

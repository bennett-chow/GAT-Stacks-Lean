import IndexTheory.Index.ContinuousOrbitPhaseOrientationLocal
import IndexTheory.Index.OrbitPhaseRegularity
import Mathlib.Tactic.Linter

/-! Continuous orientation of the actual phase kernel after cancellation
of the original orbit tangent. Local regularity and frames are constructed
internally; the source and target remain the given actual kernel bundles. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.ContinuousOrbitPhaseOrientation
open Set Topology Bundle Module
open GivenKernelOrientationSection
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {B E F V S ιK ιS : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  (A : B → E →L[ℝ] F) (L : B → E →L[ℝ] ℝ) (w : B → E)
  (hAt : Continuous A) (hLt : Continuous L) (hwt : Continuous w)
  (hA : ∀ b, (A b).IsFredholm) (hreg : ∀ b, Function.Surjective (A b))
  (hw : ∀ b, A b (w b) = 0) (hL : ∀ b, L b (w b) ≠ 0)
  (ZK : VectorBundleCore ℝ B V ιK)
  (eK : ∀ b, V ≃L[ℝ] ((A b).prod (L b)).ker)
  (HK : ZK.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
    (fun b => (A b).prod (L b)))
  (hKbase : ∀ z, (HK z).val.1 = z.1)
  (hKe : ∀ b v, (HK ⟨b,v⟩).val.2 = (eK b v : E))
  (ZS : VectorBundleCore ℝ B S ιS) (eS : ∀ b, S ≃L[ℝ] (A b).ker)
  (HS : ZS.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
  (hSbase : ∀ z, (HS z).val.1 = z.1)
  (hSe : ∀ b v, (HS ⟨b,v⟩).val.2 = (eS b v : E))
  {n m : ℕ} (hdimK : finrank ℝ V = n) (hdimS : finrank ℝ S = m)
  (bK : ∀ b, Basis (Fin n) ℝ ((A b).prod (L b)).ker)
  (σ : Fin 1 ⊕ Fin n ≃ Fin m)

include hAt hLt hwt hA hreg HK hKbase hKe HS hSbase hSe

theorem continuous_phase
    (o : ∀ b, Orientation ℝ (A b).ker (Fin m))
    (ho : Continuous (sectionRay A ZS eS hdimS o)) :
    Continuous (sectionRay (fun b => (A b).prod (L b)) ZK eK hdimK
      (fun b => OrbitPhaseOrientation.orientation (A b) (L b) (w b)
        (hw b) (hL b) (bK b) σ (o b))) := by
  let bV : Basis (Fin n) ℝ V := (Module.finBasis ℝ V).reindex (finCongr hdimK)
  let D (b : B) := (A b).prod (L b)
  have hDt : Continuous D :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hAt.prodMk hLt)
  have hD (b : B) : (D b).IsFredholm ∧ Function.Surjective (D b) :=
    OrbitPhaseRegularity.regular (A b) (L b) (w b) (hA b) (hreg b) (hw b) (hL b)
  apply continuous_iff_continuousAt.mpr
  intro b₀
  let R₀ := RegularFredholmKernelOrientation.rightInverse (D b₀) (hD b₀).1
  have hR₀ : (D b₀).comp R₀ = ContinuousLinearMap.id ℝ (F × ℝ) :=
    RegularFredholmKernelOrientation.comp_rightInverse (D b₀) (hD b₀).1 (hD b₀).2
  let U := D ⁻¹' SplitKernelFamily.domain (D b₀) R₀ hR₀
  have hu : IsOpen U := (SplitKernelFamily.isOpen_domain (D b₀) R₀ hR₀).preimage hDt
  have hb₀ : b₀ ∈ U := SplitKernelFamily.center_mem_domain (D b₀) R₀ hR₀
  let T (b : U) : SplitKernelFamily.domain (D b₀) R₀ hR₀ := ⟨D b.val,b.property⟩
  have hT : Continuous T := (hDt.comp continuous_subtype_val).subtype_mk _
  let k (b : U) : V ≃L[ℝ] (D b.val).ker :=
    (eK b₀).trans (SplitKernelFamily.kernelEquiv (D b₀) R₀ hR₀ b.property)
  have hk : Continuous (fun b : U =>
      (D b.val).ker.subtypeL.comp (k b).toContinuousLinearMap) := by
    have hf := (SplitKernelFamily.continuousOn_frame (D b₀) R₀ hR₀).domRestrict.comp hT
    have hc := hf.clm_comp
      (continuous_const : Continuous (fun _ : U => (eK b₀).toContinuousLinearMap))
    convert hc using 1
    funext b
    apply ContinuousLinearMap.ext
    intro v
    rfl
  let c : S ≃L[ℝ] ℝ × V :=
    (eS b₀).trans
      ((OrbitDirectionKernelSplit.split (A b₀) (L b₀) (w b₀) (hw b₀) (hL b₀)).symm.trans
        ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (eK b₀).symm))
  have hc := ContinuousOrbitPhaseOrientationLocal.continuous_along_phase A L w hw hL
    ZK eK HK hKbase hKe ZS eS HS hSbase hSe hdimK hdimS bV bK σ
    (Subtype.val : U → B) continuous_subtype_val (hwt.comp continuous_subtype_val)
    k hk c (fun b : U => o b.val) (ho.comp continuous_subtype_val)
  have hc' : ContinuousAt
      ((sectionRay (fun b => (A b).prod (L b)) ZK eK hdimK
        (fun b => OrbitPhaseOrientation.orientation (A b) (L b) (w b)
          (hw b) (hL b) (bK b) σ (o b))) ∘ (Subtype.val : U → B)) ⟨b₀,hb₀⟩ :=
    hc.continuousAt
  exact hu.isOpenEmbedding_subtypeVal.continuousAt_iff.mp hc'

end IndexTheory.Index.ContinuousOrbitPhaseOrientation
#lint- only unusedArguments simpNF checkType synTaut

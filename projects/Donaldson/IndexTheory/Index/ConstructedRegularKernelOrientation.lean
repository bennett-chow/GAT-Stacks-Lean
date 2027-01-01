import IndexTheory.Index.RegularFredholmKernelBundle
import IndexTheory.Index.ContinuousRegularKernelOrientation
import Mathlib.Tactic.Linter

/-! Construct the entire unstabilized regular kernel bundle, its actual
fiber maps, and its continuous cancelled orientation. Only the already
oriented augmented bundle is retained as geometric input. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ConstructedRegularKernelOrientation
open Set Topology Bundle Module
open GivenKernelOrientationSection RegularFredholmKernelOrientation
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
variable {B E F W S ιS : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

theorem of_augmented (A : B → E →L[ℝ] F) (J : B → W →L[ℝ] F)
    (hA : Continuous A) (hJ : Continuous J)
    (hFred : ∀ b, (A b).IsFredholm) (hreg : ∀ b, Function.Surjective (A b))
    (ind : ℤ) (hi : ∀ b, (A b).toLinearMap.index = ind) (b₀ : B)
    (ZS : VectorBundleCore ℝ B S ιS)
    (eS : ∀ b, S ≃L[ℝ] ((A b).coprod (J b)).ker)
    (HS : ZS.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal (fun b => (A b).coprod (J b)))
    (hSbase : ∀ z, (HS z).val.1 = z.1)
    (hSe : ∀ b v, (HS ⟨b,v⟩).val.2 = (eS b v : E × W))
    {s m : ℕ} (hdimS : finrank ℝ S = m) (bW : Basis (Fin s) ℝ W)
    (oS : ∀ b, Orientation ℝ ((A b).coprod (J b)).ker (Fin m))
    (hoS : Continuous (sectionRay (fun b => (A b).coprod (J b)) ZS eS hdimS oS)) :
    ∃ n : ℕ, ∃ ZK : VectorBundleCore ℝ B (Fin n → ℝ) B,
      ∃ HK : ZK.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A,
      ∃ eK : ∀ b, (Fin n → ℝ) ≃L[ℝ] (A b).ker,
      ∃ σ : Fin s ⊕ Fin n ≃ Fin m,
      ∃ oK : ∀ b, Orientation ℝ (A b).ker (Fin n),
        (∀ b v, (HK ⟨b,v⟩).val.2 = (eK b v : E)) ∧
        (∀ z, (HK z).val.1 = z.1) ∧
        (n : ℤ) = ind ∧ s+n=m ∧
        (∀ h : s+n=m, σ = finSumFinEquiv.trans (finCongr h)) ∧
        Continuous (sectionRay A ZK eK (by simp) oK) ∧
        ∀ (b : B) (bk : Basis (Fin n) ℝ (A b).ker),
          oK b = cancelledOrientation (A b) (hFred b) (hreg b) (J b) bW bk σ (oS b) := by
  obtain ⟨n,ZK,HK,eK,hKe,hKbase,hd⟩ :=
    RegularFredholmKernelBundle.of_family A hA hFred hreg ind hi
  let : ∀ b, FiniteDimensional ℝ (A b).ker := fun b => (hFred b).finite_ker
  let : ∀ b, FiniteDimensional ℝ ((A b).coprod (J b)).ker := fun b => (eS b).finiteDimensional
  have hkdim : finrank ℝ (A b₀).ker = n := by
    have h := (eK b₀).toLinearEquiv.finrank_eq
    simpa using h.symm
  have hwdim : finrank ℝ W = s := by
    simpa using finrank_eq_card_basis bW
  have hsdim : finrank ℝ ((A b₀).coprod (J b₀)).ker = m :=
    (eS b₀).toLinearEquiv.finrank_eq.symm.trans hdimS
  have hsum : s+n=m := by
    have h := (StabilizedKernelOrientationCancellation.split (A b₀)
      (rightInverse (A b₀) (hFred b₀)) (comp_rightInverse (A b₀) (hFred b₀) (hreg b₀))
      (J b₀)).toLinearEquiv.finrank_eq
    simpa only [finrank_prod,hwdim,hkdim,hsdim] using h
  let σ : Fin s ⊕ Fin n ≃ Fin m := finSumFinEquiv.trans (finCongr hsum)
  let bK (b : B) : Basis (Fin n) ℝ (A b).ker :=
    (Pi.basisFun ℝ (Fin n)).map (eK b).toLinearEquiv
  let oK (b : B) := cancelledOrientation (A b) (hFred b) (hreg b) (J b) bW (bK b) σ (oS b)
  refine ⟨n,ZK,HK,eK,σ,oK,hKe,hKbase,(hd b₀).2,hsum,(fun _ => rfl),?_,?_⟩
  · exact ContinuousRegularKernelOrientation.continuous_cancelled A J hA hJ hFred hreg
      ZK eK HK hKbase hKe ZS eS HS hSbase hSe (by simp) hdimS bW bK σ oS hoS
  · intro b bk
    exact cancelledOrientation_basis_independent (A b) (hFred b) (hreg b)
      (J b) bW (bK b) σ bk (oS b)

end IndexTheory.Index.ConstructedRegularKernelOrientation
#lint- only unusedArguments simpNF checkType synTaut

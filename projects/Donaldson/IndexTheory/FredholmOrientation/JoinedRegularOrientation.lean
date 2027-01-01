import IndexTheory.FredholmOrientation.JoinedEndpointOrientation
import IndexTheory.Index.ConstructedRegularKernelOrientation
import IndexTheory.Index.JointRegularFredholm
import IndexTheory.Index.LevelSetFredholmCriticalValues
import Mathlib.Tactic.Linter

/-! Importable adapter of the owner-isolated candidate06 consumer
`ActualJoinedRegularOrientationConsumer.actual_joined_regular_bundle`.
The proof is retained; this is reuse, not a new orientation construction.

The actual joined interval orientation supplies the oriented regular
fiber without an augmented endpoint bundle, endpoint orientation, regular
kernel bundle, or unstabilized orientation as an input. Every carrier and the
same stabilizer W are retained. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.FredholmOrientation.JoinedRegularOrientation
open Set Topology Bundle Module IndexTheory.Index
open scoped ContDiff
open GivenKernelOrientationSection LevelSetFredholmCriticalValues
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
variable {P E F Z V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem of_oriented_homotopy
    (G : P × E → F) (f₁ f₂ : P × E → Z)
    (hG : ContDiff ℝ ∞ G) (h₁ : ContDiff ℝ ∞ f₁)
    (W : Submodule ℝ Z) [FiniteDimensional ℝ W] (K : Set (P × E))
    (η : Z) (hη : η ∈ regularValuesWithin G f₁ K 0)
    (hlevel : ∀ x ∈ K, G x = 0 ∧ f₁ x = η)
    (hsplit : ∀ x : K, ∃ R : F →L[ℝ] P × E,
      (fderiv ℝ G x.val).comp R = ContinuousLinearMap.id ℝ F)
    (hFred : ∀ x : K, (restrictedDerivative G f₁ x.val).IsFredholm)
    (ind : ℤ) (hi : ∀ x : K, (restrictedDerivative G f₁ x.val).toLinearMap.index = ind)
    (x₀ : K)
    (ZJ : VectorBundleCore ℝ (K × Icc (0 : ℝ) 1) V ι)
    (eJ : ∀ xt : K × Icc (0 : ℝ) 1, V ≃L[ℝ]
      (JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val)).ker)
    (HJ : ZJ.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
      (fun xt : K × Icc (0 : ℝ) 1 => JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val)))
    (hJbase : ∀ z, (HJ z).val.1 = z.1)
    (hJe : ∀ xt v, (HJ ⟨xt,v⟩).val.2 = (eJ xt v : (P × E) × W))
    {w m : ℕ} (hdim : finrank ℝ V = m) (bW : Basis (Fin w) ℝ W)
    (oJ : ∀ xt : K × Icc (0 : ℝ) 1,
      Orientation ℝ (JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val)).ker (Fin m))
    (hoJ : Continuous (sectionRay
      (fun xt : K × Icc (0 : ℝ) 1 => JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val))
      ZJ eJ hdim oJ)) :
    let D := fun x : K => (fderiv ℝ G x.val).prod (fderiv ℝ f₁ x.val)
    ∃ n : ℕ, ∃ ZK : VectorBundleCore ℝ K (Fin n → ℝ) K,
      ∃ HK : ZK.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal D,
      ∃ eK : ∀ x, (Fin n → ℝ) ≃L[ℝ] (D x).ker,
      ∃ σ : Fin w ⊕ Fin n ≃ Fin m,
      ∃ oK : ∀ x, Orientation ℝ (D x).ker (Fin n),
        (∀ x v, (HK ⟨x,v⟩).val.2 = (eK x v : P × E)) ∧
        (∀ z, (HK z).val.1 = z.1) ∧
        (n : ℤ) = ind ∧ w+n=m ∧
        (∀ h : w+n=m, σ = finSumFinEquiv.trans (finCongr h)) ∧
        Continuous (sectionRay D ZK eK (by simp) oK) ∧
        ∀ (x : K) (R : F × Z →L[ℝ] P × E)
          (hR : (D x).comp R = ContinuousLinearMap.id ℝ (F × Z))
          (bk : Basis (Fin n) ℝ (D x).ker),
          oK x = StabilizedKernelOrientationCancellation.orientation (D x) R hR
            (JoinedEndpointKernel.stabilizer (F := F) W) bW bk σ
            (Orientation.map (Fin m) (JoinedEndpointKernel.endpointEquiv G f₁ f₂ W x.val).toLinearEquiv
              (oJ (x,1))) := by
  intro D
  have hdata (x : K) : (D x).IsFredholm ∧ Function.Surjective (D x) ∧
      (D x).toLinearMap.index = ind := by
    obtain ⟨R,hR⟩ := hsplit x
    obtain ⟨hf,hr,hi'⟩ := JointRegularFredholm.joint_regular
      (fderiv ℝ G x.val) (fderiv ℝ f₁ x.val) R hR (hFred x)
      (hη x.val x.property (hlevel x.val x.property).1 (hlevel x.val x.property).2)
    exact ⟨hf,hr,hi'.trans (hi x)⟩
  obtain ⟨ZT,HT,eT,oT,hTe,hTb,_,hTc,hTo⟩ :=
    JoinedEndpointOrientation.construct_endpoint G f₁ f₂ hG h₁ W K
      (fun x => (hdata x).1) (fun x => (hdata x).2.1)
      ZJ eJ HJ hJbase hJe hdim oJ hoJ
  have hD : Continuous D := (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
    (((hG.continuous_fderiv (by simp)).comp continuous_subtype_val).prodMk
      ((h₁.continuous_fderiv (by simp)).comp continuous_subtype_val))
  obtain ⟨n,ZK,HK,eK,σ,oK,hKe,hKb,hindex,hdim',hcanon,hcont,hrecipe⟩ :=
    ConstructedRegularKernelOrientation.of_augmented D
      (fun _ => JoinedEndpointKernel.stabilizer (F := F) W) hD continuous_const
      (fun x => (hdata x).1) (fun x => (hdata x).2.1) ind (fun x => (hdata x).2.2) x₀
      ZT eT HT hTb hTe hdim bW oT hTc
  refine ⟨n,ZK,HK,eK,σ,oK,hKe,hKb,hindex,hdim',hcanon,hcont,?_⟩
  intro x R hR bk
  rw [hrecipe x bk, RegularFredholmKernelOrientation.cancelledOrientation_eq
    (D x) (hdata x).1 (hdata x).2.1
    (JoinedEndpointKernel.stabilizer (F := F) W) bW bk σ R hR, hTo]

end IndexTheory.FredholmOrientation.JoinedRegularOrientation
#lint- only unusedArguments simpNF checkType synTaut

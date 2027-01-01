import IndexTheory.FredholmOrientation.JoinedEndpointKernel
import IndexTheory.Index.ContinuousKernelOrientationTransfer
import IndexTheory.Index.RegularFredholmKernelOrientation
import Mathlib.Tactic.Linter

/-! Import-minimal extraction of the owner endpoint construction, with
its proof retained verbatim except namespace resolution.

Construct the endpoint augmented bundle on the same retained base and
transport the actual joined-interval orientation into it. The exact endpoint
operator equality preserves every original augmented tangent vector. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.FredholmOrientation.JoinedEndpointOrientation
open Set Topology Bundle IndexTheory.Index
open scoped ContDiff
open GivenKernelOrientationSection RegularFredholmKernelOrientation
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
variable {P E F Z V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem construct_endpoint
    (G : P × E → F) (f₁ f₂ : P × E → Z)
    (hG : ContDiff ℝ ∞ G) (h₁ : ContDiff ℝ ∞ f₁)
    (W : Submodule ℝ Z) [FiniteDimensional ℝ W] (K : Set (P × E))
    (hFred : ∀ x : K, ((fderiv ℝ G x.val).prod (fderiv ℝ f₁ x.val)).IsFredholm)
    (hreg : ∀ x : K, Function.Surjective ((fderiv ℝ G x.val).prod (fderiv ℝ f₁ x.val)))
    (ZJ : VectorBundleCore ℝ (K × Icc (0 : ℝ) 1) V ι)
    (eJ : ∀ xt : K × Icc (0 : ℝ) 1, V ≃L[ℝ]
      (JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val)).ker)
    (HJ : ZJ.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
      (fun xt : K × Icc (0 : ℝ) 1 => JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val)))
    (hJbase : ∀ z, (HJ z).val.1 = z.1)
    (hJe : ∀ xt v, (HJ ⟨xt,v⟩).val.2 = (eJ xt v : (P × E) × W))
    {n : ℕ} (hdim : Module.finrank ℝ V = n)
    (oJ : ∀ xt : K × Icc (0 : ℝ) 1,
      Orientation ℝ (JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val)).ker (Fin n))
    (hoJ : Continuous (sectionRay
      (fun xt : K × Icc (0 : ℝ) 1 => JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val))
      ZJ eJ hdim oJ)) :
    let C := fun x : K => ((fderiv ℝ G x.val).prod (fderiv ℝ f₁ x.val)).coprod
      (JoinedEndpointKernel.stabilizer (F := F) W)
    ∃ ZT : VectorBundleCore ℝ K V K,
      ∃ HT : ZT.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal C,
      ∃ eT : ∀ x, V ≃L[ℝ] (C x).ker,
      ∃ oT : ∀ x, Orientation ℝ (C x).ker (Fin n),
        (∀ x v, (HT ⟨x,v⟩).val.2 = (eT x v : (P × E) × W)) ∧
        (∀ z, (HT z).val.1 = z.1) ∧
        (∀ x v, (eT x v).val = (eJ (x,1) v).val) ∧
        Continuous (sectionRay C ZT eT hdim oT) ∧
        ∀ x, oT x = Orientation.map (Fin n)
          (JoinedEndpointKernel.endpointEquiv G f₁ f₂ W x.val).toLinearEquiv (oJ (x,1)) := by
  intro C
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  let A (x : K) := (fderiv ℝ G x.val).prod (fderiv ℝ f₁ x.val)
  have hA : Continuous A := (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
    (((hG.continuous_fderiv (by simp)).comp continuous_subtype_val).prodMk
      ((h₁.continuous_fderiv (by simp)).comp continuous_subtype_val))
  have hC : Continuous C :=
    (ContinuousLinearMap.coprodEquivL ℝ).continuous.comp (hA.prodMk continuous_const)
  let R (x : K) : F × Z →L[ℝ] (P × E) × W :=
    (rightInverse (A x) (hFred x)).prod 0
  have hR (x : K) : (C x).comp (R x) = ContinuousLinearMap.id ℝ (F × Z) := by
    apply ContinuousLinearMap.ext
    intro y
    change A x (rightInverse (A x) (hFred x) y) +
      JoinedEndpointKernel.stabilizer (F := F) W 0 = y
    rw [map_zero,add_zero]
    exact congrArg (fun L : F × Z →L[ℝ] F × Z => L y)
      (comp_rightInverse (A x) (hFred x) (hreg x))
  let τ (x : K) : K × Icc (0 : ℝ) 1 := (x,1)
  have hτ : Continuous τ := continuous_id.prodMk continuous_const
  let q (x : K) := JoinedEndpointKernel.endpointEquiv G f₁ f₂ W x.val
  let eT (x : K) : V ≃L[ℝ] (C x).ker := (eJ (τ x)).trans (q x)
  let ZT := StabilizedKernelAtlas.core C hC R hR eT
  let HT := StabilizedKernelAtlas.totalHomeomorph C hC R hR eT
  let oT (x : K) := Orientation.map (Fin n) (q x).toLinearEquiv (oJ (τ x))
  refine ⟨ZT,HT,eT,oT,?_,?_,?_,?_,fun _ => rfl⟩
  · exact StabilizedKernelAtlas.totalHomeomorph_fiber C hC R hR eT
  · exact StabilizedKernelAtlas.totalHomeomorph_base C hC R hR eT
  · intro x v
    rfl
  · exact ContinuousKernelOrientationTransfer.continuous_transfer
      (fun xt : K × Icc (0 : ℝ) 1 => JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val))
      ZJ eJ HJ hJbase hJe C ZT eT HT
      (StabilizedKernelAtlas.totalHomeomorph_base C hC R hR eT)
      (StabilizedKernelAtlas.totalHomeomorph_fiber C hC R hR eT)
      hdim τ hτ q (fun _ => ContinuousLinearMap.id ℝ ((P × E) × W)) continuous_const
      (fun _ _ => rfl) (fun x => oJ (τ x)) (hoJ.comp hτ)

end IndexTheory.FredholmOrientation.JoinedEndpointOrientation
#lint- only unusedArguments simpNF checkType synTaut

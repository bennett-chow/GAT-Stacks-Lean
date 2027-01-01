import Continuation.SpinCCompatibility.Donor.FrameRegularity4
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Selected donor NativeSmoothRegularity declarations at the preserved Integration pins.
Exact source revisions and adaptations are recorded in Evidence/donor-provenance.json. -/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

section DerivativeRegularity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*}
variable [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contMDiffAt_mvfderiv_vector_apply
    {f : M → F} {X : ∀ x, TangentSpace I x} {x₀ : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) ∞ f x₀)
    (hX : ContMDiffAt I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) x₀) :
    ContMDiffAt I 𝓘(ℝ, F) ∞ (fun x => mvfderiv I f x (X x)) x₀ := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  let Xcoord : M → E := fun x => e.continuousLinearMapAt ℝ x (X x)
  have hXcoord : ContMDiffAt I 𝓘(ℝ, E) ∞ Xcoord x₀ := by
    have htop : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun x => (e ⟨x, X x⟩).2) x₀ :=
      (e.contMDiffAt_section_iff (by simp [e])).mp hX
    apply htop.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds (by simp [e])] with x hx
    have hcoe : ⇑(e.linearMapAt ℝ x) = fun z => (e ⟨x, z⟩).2 :=
      e.coe_linearMapAt_of_mem (R := ℝ) hx
    simp [Xcoord, Bundle.Trivialization.continuousLinearMapAt_apply, hcoe]
  have hF : ContMDiffAt (I.prod I) 𝓘(ℝ, F) ∞
      (fun p : M × M => f p.2) (x₀, x₀) :=
    hf.comp (x₀, x₀) contMDiffAt_snd
  have hApply := ContMDiffAt.mfderiv_apply
    (I := I) (I' := 𝓘(ℝ, F)) (f := fun (_ : M) (x : M) => f x)
    (g := fun x : M => x) (g₁ := fun x : M => x) (g₂ := Xcoord)
    (x₀ := x₀) (m := ∞) hF contMDiffAt_id contMDiffAt_id hXcoord (by simp)
  apply hApply.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (by simp [e])] with x hx
  have hx_source : x ∈ (chartAt H x₀).source := by
    simpa [e, TangentBundle.trivializationAt_baseSet] using hx
  have hf_source : f x ∈ (chartAt F (f x₀)).source := by
    rw [chartAt_self_eq]
    exact Set.mem_univ _
  rw [inTangentCoordinates_eq (I := I) (I' := 𝓘(ℝ, F))
    (f := fun x : M => x) (g := f)
    (ϕ := fun x : M => mfderiv I 𝓘(ℝ, F) f x) hx_source hf_source]
  have htarget : (tangentBundleCore 𝓘(ℝ, F) F).coordChange
      (achart F (f x)) (achart F (f x₀)) (f x) = (1 : F →L[ℝ] F) := by simp
  have hsource := (TangentBundle.symmL_trivializationAt_eq_core
    (𝕜 := ℝ) (I := I) (b₀ := x₀) (b := x) hx_source).symm
  have hcancel : e.symmL ℝ x (Xcoord x) = X x :=
    e.symmL_continuousLinearMapAt (R := ℝ) hx (X x)
  rw [htarget]
  erw [hsource]
  change (mfderiv I 𝓘(ℝ, F) f x) (X x) =
    (mfderiv I 𝓘(ℝ, F) f x) (e.symmL ℝ x (Xcoord x))
  rw [hcancel]

end DerivativeRegularity

section Manifold
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

namespace SpinCFrameRegularity4
variable {A g q} (R : SpinCFrameRegularity4 A g q)
include R

set_option backward.isDefEq.respectTransparency false in
theorem matrixForm_smooth (i : ι) (a : Fin 4) :
    ContMDiffOn I 𝓘(ℝ, SpinMatrix) ∞ (fun x => A.matrixForm i x
      (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) (C.baseSet i) := by
  have hr : ContDiff ℝ ∞ rotationCoefficients := rotationCoefficients.contDiff
  have hm : ContDiff ℝ ∞ spinCMatrixCLM := by apply ContinuousLinearMap.contDiff
  exact hm.contMDiff.comp_contMDiffOn
    ((hr.contMDiff.comp_contMDiffOn (R.tangent_smooth i a)).prodMk_space (R.determinant_smooth i a))

theorem positiveForm_smooth (i : ι) (a : Fin 4) :
    ContMDiffOn I 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors) ∞ (fun x => A.positiveForm i x
      (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) (C.baseSet i) := by
  let L : SpinMatrix →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors) :=
    (ContinuousLinearMap.restrictScalarsL ℂ positiveSpinors positiveSpinors ℝ ℝ).comp
      positiveActionMatrixCLM
  have hL : ContDiff ℝ ∞ L := by apply ContinuousLinearMap.contDiff
  exact hL.contMDiff.comp_contMDiffOn (R.matrixForm_smooth i a)

theorem negativeForm_smooth (i : ι) (a : Fin 4) :
    ContMDiffOn I 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors) ∞ (fun x => A.negativeForm i x
      (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) (C.baseSet i) := by
  let L : SpinMatrix →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors) :=
    (ContinuousLinearMap.restrictScalarsL ℂ negativeSpinors negativeSpinors ℝ ℝ).comp
      negativeActionMatrixCLM
  have hL : ContDiff ℝ ∞ L := by apply ContinuousLinearMap.contDiff
  exact hL.contMDiff.comp_contMDiffOn (R.matrixForm_smooth i a)

end SpinCFrameRegularity4
end Manifold

end
end IndexTheory.Index.Spin4

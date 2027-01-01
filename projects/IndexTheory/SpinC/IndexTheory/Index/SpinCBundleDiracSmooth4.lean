import IndexTheory.Index.SpinCBundleDirac4
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smooth global chiral Dirac operators

Smoothness is derived from the actual tangent frame sections and the Cartan
and determinant connection components in those frames. No output regularity
is included as a field. The operators retain the original complex smooth
section modules on the actual cocycle bundles.
-/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

section DerivativeRegularity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth vector-valued function differentiated along a smooth actual
tangent section is smooth locally. This extends the pinned DG scalar proof
without requiring a globally smooth extension of the local tangent section. -/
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

/-- Geometric smoothness of the actual frame sections and actual connection
components. There is no connection/Dirac output-smoothness field. -/
structure SpinCFrameRegularity4 : Prop where
  frame_smooth : ∀ (i : ι) (a : Fin 4),
    ContMDiffOn I I.tangent ∞ (fun x =>
      (⟨x, ((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)⟩ : TangentBundle I M))
      (C.baseSet i)
  tangent_smooth : ∀ (i : ι) (a : Fin 4),
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) ∞
      (fun x => A.tangentForm i x
        (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) (C.baseSet i)
  determinant_smooth : ∀ (i : ι) (a : Fin 4),
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => A.determinantForm i x
      (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) (C.baseSet i)

namespace SpinCFrameRegularity4

variable {A g q} (R : SpinCFrameRegularity4 A g q)
include R

set_option backward.isDefEq.respectTransparency false in
/-- Smooth Cartan and determinant components induce smooth actual full
spinor matrix components, including the determinant one-half coefficient. -/
theorem matrixForm_smooth (i : ι) (a : Fin 4) :
    ContMDiffOn I 𝓘(ℝ, SpinMatrix) ∞ (fun x => A.matrixForm i x
      (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) (C.baseSet i) := by
  have hr : ContDiff ℝ ∞ rotationCoefficients := rotationCoefficients.contDiff
  have hm : ContDiff ℝ ∞ spinCMatrixCLM := by apply ContinuousLinearMap.contDiff
  exact hm.contMDiff.comp_contMDiffOn
    ((hr.contMDiff.comp_contMDiffOn (R.tangent_smooth i a)).prodMk_space (R.determinant_smooth i a))

set_option backward.isDefEq.respectTransparency false in
/-- Canonical restriction gives smooth positive connection components. -/
theorem positiveForm_smooth (i : ι) (a : Fin 4) :
    ContMDiffOn I 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors) ∞ (fun x => A.positiveForm i x
      (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) (C.baseSet i) := by
  let L : SpinMatrix →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors) :=
    (ContinuousLinearMap.restrictScalarsL ℂ positiveSpinors positiveSpinors ℝ ℝ).comp
      positiveActionMatrixCLM
  have hL : ContDiff ℝ ∞ L := by apply ContinuousLinearMap.contDiff
  exact hL.contMDiff.comp_contMDiffOn (R.matrixForm_smooth i a)

set_option backward.isDefEq.respectTransparency false in
/-- Canonical restriction gives smooth negative connection components. -/
theorem negativeForm_smooth (i : ι) (a : Fin 4) :
    ContMDiffOn I 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors) ∞ (fun x => A.negativeForm i x
      (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) (C.baseSet i) := by
  let L : SpinMatrix →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors) :=
    (ContinuousLinearMap.restrictScalarsL ℂ negativeSpinors negativeSpinors ℝ ℝ).comp
      negativeActionMatrixCLM
  have hL : ContDiff ℝ ∞ L := by apply ContinuousLinearMap.contDiff
  exact hL.contMDiff.comp_contMDiffOn (R.matrixForm_smooth i a)

end SpinCFrameRegularity4

/-- Smooth geometric frame and connection data make the actual global
positive chiral Dirac output a smooth section of the opposite bundle. -/
theorem contMDiff_bundleDiracPlus [I.Boundaryless]
    (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun x => (⟨x, bundleDiracPlus A g q s x⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  intro x
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  have hnhds := (C.isOpen_baseSet i).mem_nhds hx
  let : MemTrivializationAtlas (C.positiveRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  let : MemTrivializationAtlas (C.negativeRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  have hscoord : ContMDiffAt I 𝓘(ℝ, positiveSpinors) ∞
      (coreChartCoordinates C.positiveRealCore i s) x :=
    ((C.positiveRealCore.localTriv i).contMDiffAt_section_iff hx).mp s.contMDiff.contMDiffAt
  apply ((C.negativeRealCore.localTriv i).contMDiffAt_section_iff hx).mpr
  have hlocal : ContMDiffAt I 𝓘(ℝ, negativeSpinors) ∞ (fun y =>
      ∑ a : Fin 4, chiralSymbolPlus (EuclideanSpace.single a 1)
        (mvfderiv I (coreChartCoordinates C.positiveRealCore i s) y
          (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) +
        A.positiveForm i y (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
          (coreChartCoordinates C.positiveRealCore i s y))) x := by
    apply ContMDiffAt.sum
    intro a _
    have hd := contMDiffAt_mvfderiv_vector_apply hscoord
      ((R.frame_smooth i a).contMDiffAt hnhds)
    have hB := (R.positiveForm_smooth i a).contMDiffAt hnhds
    let L : positiveSpinors →L[ℝ] negativeSpinors :=
      (chiralSymbolPlus (EuclideanSpace.single a 1)).toContinuousLinearMap.restrictScalars ℝ
    have hL : ContDiff ℝ ∞ L := L.contDiff
    exact hL.contMDiff.contMDiffAt.comp x (hd.add (hB.clm_apply hscoord))
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hnhds] with y hy
  exact bundleDiracPlus_localFormula A g q hq s.mdifferentiableAt i hy

/-- The genuine positive chiral Dirac map between the original complex
smooth-section modules, with smoothness proved from geometric coefficients. -/
def smoothBundleDiracPlus [I.Boundaryless]
    (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q) :
    ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber →ₗ[ℂ]
      ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber where
  toFun s := ⟨bundleDiracPlus A g q s, contMDiff_bundleDiracPlus A g q hq R s⟩
  map_add' s t := by
    apply ContMDiffSection.ext
    intro x
    exact congrArg (fun u => u x) ((bundleDiracPlusLinear A g q).map_add s t)
  map_smul' z s := by
    apply ContMDiffSection.ext
    intro x
    exact congrArg (fun u => u x) ((bundleDiracPlusLinear A g q).map_smul z s)

/-- The smooth bundled operator evaluates to the previously constructed
actual Dirac contraction, without changing the section carrier. -/
theorem smoothBundleDiracPlus_apply [I.Boundaryless]
    (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) (x : M) :
    smoothBundleDiracPlus A g q hq R s x = bundleDiracPlus A g q s x := rfl

/-- Smooth geometric frame and connection data make the actual global
negative chiral Dirac output a smooth section of the opposite bundle. -/
theorem contMDiff_bundleDiracMinus [I.Boundaryless]
    (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun x => (⟨x, bundleDiracMinus A g q s x⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  intro x
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  have hnhds := (C.isOpen_baseSet i).mem_nhds hx
  let : MemTrivializationAtlas (C.negativeRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  let : MemTrivializationAtlas (C.positiveRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  have hscoord : ContMDiffAt I 𝓘(ℝ, negativeSpinors) ∞
      (coreChartCoordinates C.negativeRealCore i s) x :=
    ((C.negativeRealCore.localTriv i).contMDiffAt_section_iff hx).mp s.contMDiff.contMDiffAt
  apply ((C.positiveRealCore.localTriv i).contMDiffAt_section_iff hx).mpr
  have hlocal : ContMDiffAt I 𝓘(ℝ, positiveSpinors) ∞ (fun y =>
      ∑ a : Fin 4, chiralSymbolMinus (EuclideanSpace.single a 1)
        (mvfderiv I (coreChartCoordinates C.negativeRealCore i s) y
          (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) +
        A.negativeForm i y (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
          (coreChartCoordinates C.negativeRealCore i s y))) x := by
    apply ContMDiffAt.sum
    intro a _
    have hd := contMDiffAt_mvfderiv_vector_apply hscoord
      ((R.frame_smooth i a).contMDiffAt hnhds)
    have hB := (R.negativeForm_smooth i a).contMDiffAt hnhds
    let L : negativeSpinors →L[ℝ] positiveSpinors :=
      (chiralSymbolMinus (EuclideanSpace.single a 1)).toContinuousLinearMap.restrictScalars ℝ
    have hL : ContDiff ℝ ∞ L := L.contDiff
    exact hL.contMDiff.contMDiffAt.comp x (hd.add (hB.clm_apply hscoord))
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hnhds] with y hy
  exact bundleDiracMinus_localFormula A g q hq s.mdifferentiableAt i hy

/-- The genuine negative chiral Dirac map between the original complex
smooth-section modules, with smoothness proved from geometric coefficients. -/
def smoothBundleDiracMinus [I.Boundaryless]
    (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q) :
    ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber →ₗ[ℂ]
      ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber where
  toFun s := ⟨bundleDiracMinus A g q s, contMDiff_bundleDiracMinus A g q hq R s⟩
  map_add' s t := by
    apply ContMDiffSection.ext
    intro x
    exact congrArg (fun u => u x) ((bundleDiracMinusLinear A g q).map_add s t)
  map_smul' z s := by
    apply ContMDiffSection.ext
    intro x
    exact congrArg (fun u => u x) ((bundleDiracMinusLinear A g q).map_smul z s)

/-- The smooth bundled operator evaluates to the previously constructed
actual Dirac contraction, without changing the section carrier. -/
theorem smoothBundleDiracMinus_apply [I.Boundaryless]
    (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) (x : M) :
    smoothBundleDiracMinus A g q hq R s x = bundleDiracMinus A g q s x := rfl

end Manifold
end
end IndexTheory.Index.Spin4

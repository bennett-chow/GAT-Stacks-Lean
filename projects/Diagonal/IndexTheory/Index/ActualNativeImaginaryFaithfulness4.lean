import IndexTheory.Index.ActualTwoFormNativeEvaluation4
import IndexTheory.Index.MetricComplexTwoFormCore4
import IndexTheory.Index.SmoothDPlus4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualNativeImaginaryFaithfulness4
open ActualTwoFormNativeEvaluation4 MetricTwoFormRange4
open Bundle DifferentialGeometry Filter Set
open MetricComplexTwoForm4 TwoFormRepresentation4 Spin4 Spin4.IntrinsicCurvatureAction4
open Spin4.BundleCliffordCompatibility4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M)

/-- The genuine imaginary C6 range is detected by its six imaginary
coefficients. This statement is not valid on arbitrary complex C6 values. -/
theorem imaginary_zero_of_im_coordinates (z : C6)
    (him : conjugation z = -z) (hz : ∀ p, (z p).im=0) : z=0 := by
  ext p
  apply Complex.ext
  · have h := congrArg (fun w : C6 => (w p).re) him
    change (z p).re = -(z p).re at h
    change (z p).re=0
    linarith only [h]
  · exact hz p

/-- On the actual common native chart, the sixteen native basis evaluations
faithfully detect an imaginary physical two-form. The genuine coframe and
chart inverse are used, rather than an assumed invertible surrogate matrix. -/
theorem native_basis_faithful_on_imaginary
    (q : ∀ x, MetricTangentCoframe g x) (a x : M)
    (hxa : x ∈ (chartAt H a).source) (z : C6)
    (him : conjugation z = -z)
    (hz : ∀ i k : Fin 4,
      nativeTwoEvaluation g q a (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) x z=0) :
    z=0 := by
  let e := trivializationAt R4 (TangentSpace I) a
  have he : x ∈ e.baseSet := by
    simpa only [e,TangentBundle.trivializationAt_baseSet] using hxa
  let B : R4 [⋀^Fin 2]→L[ℝ] ℂ :=
    ((coordinatesEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).symm z).compContinuousLinearMap
      (((q x).toContinuousLinearEquiv g).toContinuousLinearMap.comp (e.symmL ℝ x))
  let R := Complex.imCLM.compContinuousAlternatingMap B
  have hR : R=0 := by
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext_alternating
    intro v _
    simp only [ContinuousAlternatingMap.coe_toAlternatingMap,
      OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    change (B (fun j => EuclideanSpace.single (v j) (1 : ℝ))).im=0
    have hv : (fun j : Fin 2 => EuclideanSpace.single (v j) (1 : ℝ)) =
        ![EuclideanSpace.single (v 0) (1 : ℝ),EuclideanSpace.single (v 1) (1 : ℝ)] := by
      funext j
      fin_cases j <;> rfl
    rw [hv]
    exact hz (v 0) (v 1)
  apply imaginary_zero_of_im_coordinates z him
  intro p
  let U := e.continuousLinearMapAt ℝ x
    (((q x).toContinuousLinearEquiv g).symm (EuclideanSpace.single (pairFirst p) 1))
  let V := e.continuousLinearMapAt ℝ x
    (((q x).toContinuousLinearEquiv g).symm (EuclideanSpace.single (pairSecond p) 1))
  have h := congrArg (fun A : R4 [⋀^Fin 2]→L[ℝ] ℝ => A ![U,V]) hR
  change (B ![U,V]).im=0 at h
  change (((coordinatesEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).symm z)
    (fun j => ((q x).toContinuousLinearEquiv g) (e.symmL ℝ x (![U,V] j)))).im=0 at h
  have hv : (fun j : Fin 2 => ((q x).toContinuousLinearEquiv g) (e.symmL ℝ x (![U,V] j))) =
      ![EuclideanSpace.single (pairFirst p) 1,EuclideanSpace.single (pairSecond p) 1] := by
    funext j
    fin_cases j
    · change ((q x).toContinuousLinearEquiv g) (e.symmL ℝ x U) = EuclideanSpace.single (pairFirst p) 1
      simp only [U,e.symmL_continuousLinearMapAt he,ContinuousLinearEquiv.apply_symm_apply]
    · change ((q x).toContinuousLinearEquiv g) (e.symmL ℝ x V) = EuclideanSpace.single (pairSecond p) 1
      simp only [V,e.symmL_continuousLinearMapAt he,ContinuousLinearEquiv.apply_symm_apply]
  rw [hv] at h
  have hc := congrArg (fun w : C6 => (w p).im)
    ((coordinatesEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).apply_symm_apply z)
  have hc' : (((coordinatesEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).symm z)
      ![EuclideanSpace.single (pairFirst p) 1,EuclideanSpace.single (pairSecond p) 1]).im =
      (z p).im := by
    simpa only [coordinatesEquiv_apply,coordinates,complexFormCoordinates,
      OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply] using hc
  exact hc'.symm.trans h
end IndexTheory.Index.ActualNativeImaginaryFaithfulness4
#print axioms IndexTheory.Index.ActualNativeImaginaryFaithfulness4.native_basis_faithful_on_imaginary
#lint- only unusedArguments simpNF synTaut

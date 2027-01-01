import IndexTheory.Topology.CylinderBoundaryFaces
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Tangent

/-! # Differentials of the actual cylinder face parametrizations -/

noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Geometry.Boundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {a b : ℝ} (hab : a < b)
  (C : SmoothBoundaryAtlas ((𝓡 n).prod 𝓘(ℝ, ℝ)) (n+1)
    (univ ×ˢ Icc a b : Set (M × ℝ)))

/-- The upper face differential, followed by both actual inclusions, is the
spatial inclusion v ↦ (v,0). -/
theorem cylinderUpperBoundaryDiffeomorph_mfderiv_val (x : M)
    (v : TangentSpace (𝓡 n) x) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let F := C.cylinderUpperBoundaryDiffeomorph hab
    mfderiv (𝓡∂ (n+1)) ((𝓡 n).prod 𝓘(ℝ, ℝ))
      (Subtype.val : ↥(univ ×ˢ Icc a b : Set (M × ℝ)) → M × ℝ) (F x).val.val
      (boundaryInclusionMfderiv (F x).val
        (mfderiv (𝓡 n) (HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))) F x v)) = (v,0) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc a b : Set (M × ℝ))
  let F := C.cylinderUpperBoundaryDiffeomorph hab
  dsimp only
  have hq := contMDiff_boundaryLevelInclusion (fun y : K => y.val.2) b a hab.ne.symm
    (continuous_snd.comp continuous_subtype_val)
    (fun y hy => ((C.cylinder_isBoundaryPoint_iff hab y).mp hy).symm)
  have hdq := mfderiv_boundaryLevelInclusion (fun y : K => y.val.2) b a hab.ne.symm
    (continuous_snd.comp continuous_subtype_val)
    (fun y hy => ((C.cylinder_isBoundaryPoint_iff hab y).mp hy).symm) (F x)
  have hc := mfderiv_comp x
    ((C.contMDiff_subtype_val.comp hq).mdifferentiableAt (by simp))
    (F.contMDiff.mdifferentiableAt (by simp))
  have hi := mfderiv_comp (F x)
    (C.contMDiff_subtype_val.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
  have hp : HasMFDerivAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ))
      (fun y : M => (y,b)) x
      ((ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x)).prod
        (0 : TangentSpace (𝓡 n) x →L[ℝ] ℝ)) :=
    (hasMFDerivAt_id x).prodMk (hasMFDerivAt_const b x)
  have heval := congrArg (fun L => L v) hp.mfderiv
  have hcc := congrArg (fun L => L v) hc
  have hii := congrArg (fun L => L (mfderiv (𝓡 n)
    (HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))) F x v)) hi
  have hqq := congrArg (fun L =>
    mfderiv (𝓡∂ (n+1)) ((𝓡 n).prod 𝓘(ℝ, ℝ))
      (Subtype.val : K → M × ℝ) (F x).val.val
      (L (mfderiv (𝓡 n) (HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))) F x v))) hdq
  exact hqq.symm.trans (hii.symm.trans (hcc.symm.trans heval))

/-- The lower face has the same spatial differential; its sign difference is
therefore entirely the outward-normal orientation. -/
theorem cylinderLowerBoundaryDiffeomorph_mfderiv_val (x : M)
    (v : TangentSpace (𝓡 n) x) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let F := C.cylinderLowerBoundaryDiffeomorph hab
    mfderiv (𝓡∂ (n+1)) ((𝓡 n).prod 𝓘(ℝ, ℝ))
      (Subtype.val : ↥(univ ×ˢ Icc a b : Set (M × ℝ)) → M × ℝ) (F x).val.val
      (boundaryInclusionMfderiv (F x).val
        (mfderiv (𝓡 n) (HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))) F x v)) = (v,0) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc a b : Set (M × ℝ))
  let F := C.cylinderLowerBoundaryDiffeomorph hab
  dsimp only
  have hq := contMDiff_boundaryLevelInclusion (fun y : K => y.val.2) a b hab.ne
    (continuous_snd.comp continuous_subtype_val)
    (fun y hy => (C.cylinder_isBoundaryPoint_iff hab y).mp hy)
  have hdq := mfderiv_boundaryLevelInclusion (fun y : K => y.val.2) a b hab.ne
    (continuous_snd.comp continuous_subtype_val)
    (fun y hy => (C.cylinder_isBoundaryPoint_iff hab y).mp hy) (F x)
  have hc := mfderiv_comp x
    ((C.contMDiff_subtype_val.comp hq).mdifferentiableAt (by simp))
    (F.contMDiff.mdifferentiableAt (by simp))
  have hi := mfderiv_comp (F x)
    (C.contMDiff_subtype_val.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
  have hp : HasMFDerivAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ))
      (fun y : M => (y,a)) x
      ((ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x)).prod
        (0 : TangentSpace (𝓡 n) x →L[ℝ] ℝ)) :=
    (hasMFDerivAt_id x).prodMk (hasMFDerivAt_const a x)
  have heval := congrArg (fun L => L v) hp.mfderiv
  have hcc := congrArg (fun L => L v) hc
  have hii := congrArg (fun L => L (mfderiv (𝓡 n)
    (HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))) F x v)) hi
  have hqq := congrArg (fun L =>
    mfderiv (𝓡∂ (n+1)) ((𝓡 n).prod 𝓘(ℝ, ℝ))
      (Subtype.val : K → M × ℝ) (F x).val.val
      (L (mfderiv (𝓡 n) (HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))) F x v))) hdq
  exact hqq.symm.trans (hii.symm.trans (hcc.symm.trans heval))

end DifferentialGeometry.Topology.SmoothBoundaryAtlas

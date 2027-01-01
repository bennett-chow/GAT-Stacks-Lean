import IndexTheory.Topology.BallBoundaryNormal
import IndexTheory.Integration.EuclideanVolumeForm
import IndexTheory.Integration.BoundaryVolumeForm
import DifferentialGeometry.Topology.Manifold.SphereOrientation

/-! # The unit-ball boundary has the canonical outward sphere orientation -/
noncomputable section
open Set Metric Manifold Module Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ}
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
  ⟨by simp⟩
variable (C : SmoothBoundaryAtlas (𝓡 (n+1)) (n+1)
  (closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1))

/-- Both actual inclusions recover precisely the standard sphere differential. -/
theorem closedBallBoundaryDiffeomorph_mfderiv_val
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
    (v : TangentSpace (𝓡 n) x) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let F := C.closedBallBoundaryDiffeomorph
    mfderiv (𝓡∂ (n+1)) (𝓡 (n+1))
      (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1 →
        EuclideanSpace ℝ (Fin (n+1))) (F x).val
      (boundaryInclusionMfderiv (F x)
        (mfderiv (𝓡 n) (HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))) F x v)) =
      mfderiv (𝓡 n) (𝓡 (n+1))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 →
          EuclideanSpace ℝ (Fin (n+1))) x v := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  let K := closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1
  let F := C.closedBallBoundaryDiffeomorph
  have h₁ := mfderiv_comp x
    ((C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff).mdifferentiableAt (by simp))
    (F.contMDiff.mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp (F x)
    (C.contMDiff_subtype_val.mdifferentiableAt (by simp))
    (boundaryInclusion_contMDiff.mdifferentiableAt (by simp))
  have h₁v := congrArg (fun L => L v) h₁
  have h₂v := congrArg (fun L => L (mfderiv (𝓡 n)
    (HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))) F x v)) h₂
  exact h₂v.symm.trans h₁v.symm

/-- The sphere-to-ball-boundary identity respects outward-normal-first orientation. -/
theorem closedBallBoundaryDiffeomorph_preservesOrientation (hn : 1 ≤ n) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let o := ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation (by simp)
    C.closedBallBoundaryDiffeomorph.preservesOrientation (sphereOrientation n hn)
      (IndexTheory.boundaryOrientation (C.inducedMetric euclideanMetric) (C.orientation o)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let : NeZero n := ⟨by omega⟩
  dsimp only
  intro x
  let F := C.closedBallBoundaryDiffeomorph
  let y := F x
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  let o := ManifoldOrientation.modelSpace e.toBasis.orientation (by simp)
  let g := C.inducedMetric euclideanMetric
  let K := closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1
  let L := mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → EuclideanSpace ℝ (Fin (n+1))) y.val
  let b := ((sphereOrientation n hn).orientation x).someBasis (by
    simpa only [Fintype.card_fin] using
      ((tangentSpaceCastModel (𝓡 n) x).toLinearEquiv.finrank_eq.trans
        finrank_euclideanSpace_fin).symm)
  have hb : b.orientation = (sphereOrientation n hn).orientation x := Orientation.someBasis_orientation _ _
  let c := b.map (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have hv : ∀ i, L (boundaryInclusionMfderiv y (c i)) =
      mfderiv (𝓡 n) (𝓡 (n+1)) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 →
        EuclideanSpace ℝ (Fin (n+1))) x (b i) := by
    intro i
    exact C.closedBallBoundaryDiffeomorph_mfderiv_val x (b i)
  have hν : L (outwardNormal g y) = x.val := C.closedBall_outwardNormal_mfderiv y
  have he : IndexTheory.metricVolumeFormAt euclideanMetric o y.val.val = e.toBasis.continuousDet :=
    (IndexTheory.metricVolumeForm_apply euclideanMetric o y.val.val).symm.trans
      (congrArg (fun α => α y.val.val) (IndexTheory.metricVolumeForm_euclidean e))
  have hc : c.orientation = (IndexTheory.boundaryOrientation g (C.orientation o)).orientation y := by
    apply (IndexTheory.boundaryOrientation_basis_iff g (C.orientation o) y c).mpr
    have hvol := congrArg (fun A => A (Fin.cons (outwardNormal g y)
      (fun i => boundaryInclusionMfderiv y (c i))))
      (C.volumeFormAt_inclusion euclideanMetric o y.val)
    have hvec : (fun i => L ((Fin.cons (outwardNormal g y)
      (fun j => boundaryInclusionMfderiv y (c j)) : Fin (n+1) → TangentSpace (𝓡∂ (n+1)) y.val) i)) =
      Fin.cons x.val (fun i => mfderiv (𝓡 n) (𝓡 (n+1))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 →
          EuclideanSpace ℝ (Fin (n+1))) x (b i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hν
      · exact hv j
    have hvalue : IndexTheory.metricVolumeFormAt g (C.orientation o) y.val
        (Fin.cons (outwardNormal g y) (fun i => boundaryInclusionMfderiv y (c i))) =
        sphereOutwardDeterminant n x b := by
      rw [← hvol]
      change IndexTheory.metricVolumeFormAt euclideanMetric o y.val.val
        (fun i => L ((Fin.cons (outwardNormal g y)
          (fun j => boundaryInclusionMfderiv y (c j)) : Fin (n+1) → TangentSpace (𝓡∂ (n+1)) y.val) i)) = _
      rw [hvec, he]
      rfl
    exact lt_of_lt_of_eq ((sphereOrientation_characterization n hn x b).mp hb) hvalue.symm
  change Orientation.map (Fin n) (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    ((sphereOrientation n hn).orientation x) = _
  rw [← hb, ← Basis.orientation_map]
  exact hc

end DifferentialGeometry.Topology.SmoothBoundaryAtlas

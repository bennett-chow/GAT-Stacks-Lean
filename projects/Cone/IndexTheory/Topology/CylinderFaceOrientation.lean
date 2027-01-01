import IndexTheory.Topology.CylinderFaceDifferentials
import IndexTheory.Topology.CylinderNormalSigns
import IndexTheory.Integration.ProductVolume4
import IndexTheory.Integration.BoundaryOrientationTopForm
import IndexTheory.Integration.SmoothDomainMetric

/-! # Outward-first orientations of the two cylinder faces -/

noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {a b : ℝ} (hab : a < b)
  (C : SmoothBoundaryAtlas ((𝓡 3).prod 𝓘(ℝ, ℝ)) 4
    (univ ×ˢ Icc a b : Set (M × ℝ)))

/-- With time first in the ambient orientation, the upper boundary face has
exactly the original spatial orientation. The auxiliary ambient metric is arbitrary. -/
theorem cylinderUpperBoundaryDiffeomorph_preservesOrientation
    (q : SmoothRiemannianMetric ((𝓡 3).prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (g : SmoothRiemannianMetric (𝓡 3) M) (o : ManifoldOrientation (𝓡 3) M 3) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    (C.cylinderUpperBoundaryDiffeomorph hab).preservesOrientation o
      ((IndexTheory.boundaryOrientation (C.inducedMetric q)
        (C.orientation (IndexTheory.timeFirstOrientation g o))).restrictOpen
        (C.cylinderUpperBoundary hab)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro x
  let K := ↥(univ ×ˢ Icc a b : Set (M × ℝ))
  let F := C.cylinderUpperBoundaryDiffeomorph hab
  let y := (F x).val
  let L := mfderiv (𝓡∂ 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Subtype.val : K → M × ℝ) y.val
  let ν := outwardNormal (C.inducedMetric q) y
  let α := IndexTheory.timeFirstForm (IndexTheory.metricVolumeForm g o)
  let αK := DifferentialForm.pullback (Subtype.val : K → M × ℝ) C.contMDiff_subtype_val α
  obtain ⟨e, he, heo⟩ := IndexTheory.exists_pos_metricOrthonormalBasis g o x (by decide)
  let c := e.map (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have hc : c.orientation =
      (IndexTheory.boundaryOrientation (C.inducedMetric q)
        (C.orientation (IndexTheory.timeFirstOrientation g o))).orientation y := by
    apply (IndexTheory.boundaryOrientation_basis_iff_of_positive_topFormDensity
      (C.inducedMetric q) (C.orientation (IndexTheory.timeFirstOrientation g o)) αK y
      (by
        change 0 < IndexTheory.topFormDensity (C.inducedMetric q)
          (C.orientation (IndexTheory.timeFirstOrientation g o)) αK y.val
        rw [C.topFormDensity_inclusion]
        exact IndexTheory.topFormDensity_timeFirst_pos q g o y.val.val) c).mpr
    have hv : ∀ i, L (boundaryInclusionMfderiv y (c i)) = (e i,0) := by
      intro i
      exact C.cylinderUpperBoundaryDiffeomorph_mfderiv_val hab x (e i)
    have ht : 0 < (L ν).2 := by
      have h := C.cylinder_time_outwardNormal_pos (C.inducedMetric q) y (by rfl)
      have hc' := mfderiv_comp y.val mdifferentiableAt_snd
        (C.contMDiff_subtype_val.mdifferentiableAt (by simp))
      have hs := congrArg (fun A => (A (L ν) : ℝ))
        (mfderiv_snd (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (x := y.val.val))
      have hd := congrArg (fun A => (A ν : ℝ)) hc'
      have heq : (mvfderiv (I := 𝓡∂ 4) (fun z : K => z.val.2) y.val) ν = (L ν).2 :=
        hd.trans hs
      exact heq ▸ h
    have hvec : (fun i => L ((Fin.cons ν (fun j => boundaryInclusionMfderiv y (c j)) : Fin 4 → TangentSpace (𝓡∂ 4) y.val) i)) =
        Fin.cons (L ν) (fun i => (e i,0)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact hv j
    change 0 < α y.val.val (fun i => L ((Fin.cons ν
      (fun j => boundaryInclusionMfderiv y (c j)) : Fin 4 → TangentSpace (𝓡∂ 4) y.val) i))
    rw [hvec]
    have hv0 : IndexTheory.metricVolumeForm g o x e = 1 := by
      rw [IndexTheory.metricVolumeForm_apply]
      exact IndexTheory.metricVolumeFormAt_apply_basis g o x e he heo
    have heval := IndexTheory.timeFirstForm_apply_cons_spatial
      (IndexTheory.metricVolumeForm g o) y.val.val (L ν) e
    have heq : α y.val.val (Fin.cons (L ν) (fun i => (e i,0))) = (L ν).2 :=
      heval.trans ((congrArg (fun r : ℝ => (L ν).2 * r) hv0).trans (mul_one _))
    exact heq.symm ▸ ht
  change Orientation.map (Fin 3)
    (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (o.orientation x) = _
  rw [← heo, ← Basis.orientation_map]
  exact hc


/-- With time first in the ambient orientation, the lower boundary face has
exactly the opposite spatial orientation. The auxiliary ambient metric is arbitrary. -/
theorem cylinderLowerBoundaryDiffeomorph_preservesOrientation
    (q : SmoothRiemannianMetric ((𝓡 3).prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (g : SmoothRiemannianMetric (𝓡 3) M) (o : ManifoldOrientation (𝓡 3) M 3) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    (C.cylinderLowerBoundaryDiffeomorph hab).preservesOrientation o.opposite
      ((IndexTheory.boundaryOrientation (C.inducedMetric q)
        (C.orientation (IndexTheory.timeFirstOrientation g o))).restrictOpen
        (C.cylinderLowerBoundary hab)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro x
  let K := ↥(univ ×ˢ Icc a b : Set (M × ℝ))
  let F := C.cylinderLowerBoundaryDiffeomorph hab
  let y := (F x).val
  let L := mfderiv (𝓡∂ 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Subtype.val : K → M × ℝ) y.val
  let ν := outwardNormal (C.inducedMetric q) y
  let α := IndexTheory.timeFirstForm (IndexTheory.metricVolumeForm g o)
  let αK := DifferentialForm.pullback (Subtype.val : K → M × ℝ) C.contMDiff_subtype_val α
  obtain ⟨e, he, heo⟩ := IndexTheory.exists_pos_metricOrthonormalBasis g o.opposite x (by decide)
  let c := e.map (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have hc : c.orientation =
      (IndexTheory.boundaryOrientation (C.inducedMetric q)
        (C.orientation (IndexTheory.timeFirstOrientation g o))).orientation y := by
    apply (IndexTheory.boundaryOrientation_basis_iff_of_positive_topFormDensity
      (C.inducedMetric q) (C.orientation (IndexTheory.timeFirstOrientation g o)) αK y
      (by
        change 0 < IndexTheory.topFormDensity (C.inducedMetric q)
          (C.orientation (IndexTheory.timeFirstOrientation g o)) αK y.val
        rw [C.topFormDensity_inclusion]
        exact IndexTheory.topFormDensity_timeFirst_pos q g o y.val.val) c).mpr
    have hv : ∀ i, L (boundaryInclusionMfderiv y (c i)) = (e i,0) := by
      intro i
      exact C.cylinderLowerBoundaryDiffeomorph_mfderiv_val hab x (e i)
    have ht : (L ν).2 < 0 := by
      have h := C.cylinder_time_outwardNormal_neg (C.inducedMetric q) y (by rfl)
      have hc' := mfderiv_comp y.val mdifferentiableAt_snd
        (C.contMDiff_subtype_val.mdifferentiableAt (by simp))
      have hs := congrArg (fun A => (A (L ν) : ℝ))
        (mfderiv_snd (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (x := y.val.val))
      have hd := congrArg (fun A => (A ν : ℝ)) hc'
      have heq : (mvfderiv (I := 𝓡∂ 4) (fun z : K => z.val.2) y.val) ν = (L ν).2 :=
        hd.trans hs
      exact heq ▸ h
    have hvec : (fun i => L ((Fin.cons ν (fun j => boundaryInclusionMfderiv y (c j)) : Fin 4 → TangentSpace (𝓡∂ 4) y.val) i)) =
        Fin.cons (L ν) (fun i => (e i,0)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact hv j
    change 0 < α y.val.val (fun i => L ((Fin.cons ν
      (fun j => boundaryInclusionMfderiv y (c j)) : Fin 4 → TangentSpace (𝓡∂ 4) y.val) i))
    have hvol : IndexTheory.metricVolumeFormAt g o x e = -1 := by
      have h := IndexTheory.metricVolumeFormAt_apply_basis g o.opposite x e he heo
      rw [IndexTheory.metricVolumeFormAt_opposite] at h
      change -(IndexTheory.metricVolumeFormAt g o x e) = 1 at h
      linarith
    rw [hvec]
    have hv0 : IndexTheory.metricVolumeForm g o x e = -1 := by
      rw [IndexTheory.metricVolumeForm_apply]
      exact hvol
    have heval := IndexTheory.timeFirstForm_apply_cons_spatial
      (IndexTheory.metricVolumeForm g o) y.val.val (L ν) e
    have heq : α y.val.val (Fin.cons (L ν) (fun i => (e i,0))) = -(L ν).2 :=
      heval.trans ((congrArg (fun r : ℝ => (L ν).2 * r) hv0).trans (mul_neg_one _))
    exact heq.symm ▸ neg_pos.mpr ht
  change Orientation.map (Fin 3)
    (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (o.opposite.orientation x) = _
  rw [← heo, ← Basis.orientation_map]
  exact hc

end DifferentialGeometry.Topology.SmoothBoundaryAtlas

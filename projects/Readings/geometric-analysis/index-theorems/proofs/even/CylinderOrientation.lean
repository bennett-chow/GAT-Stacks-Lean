import TimeWedge
import Mathlib.Geometry.Manifold.Instances.Real
import IndexTheory.Integration.MetricVolumeForm
import IndexTheory.Integration.TopFormPositiveOrientation
import IndexTheory.Algebra.OneThreeWedge
import DifferentialGeometry.Tensor.Exterior.ZeroForm
import DifferentialGeometry.Tensor.Exterior.Pullback
import IndexTheory.Topology.CylinderFaceDifferentials
import IndexTheory.Topology.CylinderNormalSigns
import IndexTheory.Integration.ProductVolume4
import IndexTheory.Integration.BoundaryOrientationTopForm
import IndexTheory.Integration.SmoothDomainMetric
import IndexTheory.Topology.CylinderFaceOrientation
import IndexTheory.Integration.TopFormOpenRestriction
import IndexTheory.Integration.TopFormChangeVariables
import IndexTheory.Integration.CylinderBoundaryIntegral
import IndexTheory.Topology.CylinderSlices
import IndexTheory.Integration.BoundaryStokes
import IndexTheory.Tensor.ExteriorPullbackInterior
import DifferentialGeometry.Geometry.Metric.Product
import DifferentialGeometry.Geometry.Metric.Euclidean
import IndexTheory.Integration.CylinderClosedHomotopy
import IndexTheory.Topology.CylinderDomainAtlas

set_option maxHeartbeats 1600000
/-! Generalization of the corresponding IndexTheory arguments in the pinned Forms source. -/

/-! # The time-first orientation on a manifold cylinder -/

noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry

namespace IndexTheory
variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- The actual smooth form dt ∧ π₁*α on M × ℝ. -/
def timeFirstForm_general (α : DifferentialForm (𝓡 n) M n) :
    DifferentialForm ((𝓡 n).prod 𝓘(ℝ, ℝ)) (M × ℝ) (n+1) :=
  DifferentialForm.reindex Fin.finAddCongr <| DifferentialForm.wedge
    (DifferentialForm.exteriorDerivative
      (DifferentialForm.ofFunction Prod.snd contMDiff_snd))
    (DifferentialForm.pullback Prod.fst contMDiff_fst α)

omit [NeZero n] in
theorem timeFirstForm_apply_cons_spatial_general (α : DifferentialForm (𝓡 n) M n)
    (p : M × ℝ) (w : TangentSpace ((𝓡 n).prod 𝓘(ℝ, ℝ)) p)
    (v : Fin n → TangentSpace (𝓡 n) p.1) :
    timeFirstForm_general α p (Fin.cons w (fun i => (v i,0))) = w.2 * α p.1 v := by
  let A : DifferentialForm ((𝓡 n).prod 𝓘(ℝ, ℝ)) (M × ℝ) 1 := DifferentialForm.exteriorDerivative
    (DifferentialForm.ofFunction (Prod.snd : M × ℝ → ℝ) contMDiff_snd)
  let B : DifferentialForm ((𝓡 n).prod 𝓘(ℝ, ℝ)) (M × ℝ) n := DifferentialForm.pullback (Prod.fst : M × ℝ → M) contMDiff_fst α
  have hd (u : TangentSpace ((𝓡 n).prod 𝓘(ℝ, ℝ)) p) :
      A p (fun _ => u) = u.2 := by
    exact (DifferentialForm.exteriorDerivative_ofFunction_apply
      (Prod.snd : M × ℝ → ℝ) (show ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Prod.snd : M × ℝ → ℝ) from contMDiff_snd) p u).trans
      (congrArg (fun L => (L u : ℝ)) (mfderiv_snd (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (x := p)))
  have hp : B p (fun i => (v i,0)) = α p.1 v := by
    dsimp only [B]
    rw [DifferentialForm.pullback_apply, mfderiv_fst]
    rfl
  exact (EvenRank.time_wedge (A p) (B p) w (fun i => (v i,0)) (fun i => hd (v i,0))).trans
    (congrArg₂ (· * ·) (hd w) hp)

omit [NeZero n] in
/-- Evaluation on the positive time vector followed by spatial vectors. -/
theorem timeFirstForm_apply_time_cons_general (α : DifferentialForm (𝓡 n) M n)
    (p : M × ℝ) (v : Fin n → TangentSpace (𝓡 n) p.1) :
    timeFirstForm_general α p (Fin.cons (0,1) (fun i => (v i,0))) = α p.1 v := by
  exact (timeFirstForm_apply_cons_spatial_general α p (0,1) v).trans (one_mul _)

private theorem timeFirstForm_metricVolume_ne_zero
    (g : SmoothRiemannianMetric (𝓡 n) M) (o : ManifoldOrientation (𝓡 n) M n)
    (p : M × ℝ) : timeFirstForm_general (metricVolumeForm g o) p ≠ 0 := by
  intro hzero
  obtain ⟨b,hb,hbo⟩ := exists_pos_metricOrthonormalBasis g o p.1 (Nat.pos_of_ne_zero (NeZero.ne n))
  have he := timeFirstForm_apply_time_cons_general (metricVolumeForm g o) p b
  rw [hzero, metricVolumeForm_apply,
    metricVolumeFormAt_apply_basis g o p.1 b hb hbo] at he
  exact zero_ne_one he

/-- Canonical product orientation with time placed before the spatial frame. -/
def timeFirstOrientation_general (g : SmoothRiemannianMetric (𝓡 n) M)
    (o : ManifoldOrientation (𝓡 n) M n) :
    ManifoldOrientation ((𝓡 n).prod 𝓘(ℝ, ℝ)) (M × ℝ) (n+1) :=
  (timeFirstForm_general (metricVolumeForm g o)).orientation (by
    change finrank ℝ ((EuclideanSpace ℝ (Fin n)) × ℝ) = (n+1)
    simp [Module.finrank_prod]) (timeFirstForm_metricVolume_ne_zero g o)

/-- The time-first form has positive density for any metric on the product. -/
theorem topFormDensity_timeFirst_pos_general
    (q : SmoothRiemannianMetric ((𝓡 n).prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (g : SmoothRiemannianMetric (𝓡 n) M) (o : ManifoldOrientation (𝓡 n) M n)
    (p : M × ℝ) :
    0 < topFormDensity q (timeFirstOrientation_general g o)
      (timeFirstForm_general (metricVolumeForm g o)) p := by
  unfold timeFirstOrientation_general
  exact topFormDensity_orientation_pos q _ _ _ p

end IndexTheory
end

/-! # Outward-first orientations of the two cylinder faces -/

noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {a b : ℝ} (hab : a < b)
  (C : SmoothBoundaryAtlas ((𝓡 n).prod 𝓘(ℝ, ℝ)) (n+1)
    (univ ×ˢ Icc a b : Set (M × ℝ)))

/-- With time first in the ambient orientation, the upper boundary face has
exactly the original spatial orientation. The auxiliary ambient metric is arbitrary. -/
theorem cylinderUpperBoundaryDiffeomorph_preservesOrientation_general
    (q : SmoothRiemannianMetric ((𝓡 n).prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (g : SmoothRiemannianMetric (𝓡 n) M) (o : ManifoldOrientation (𝓡 n) M n) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    (C.cylinderUpperBoundaryDiffeomorph hab).preservesOrientation o
      ((IndexTheory.boundaryOrientation (C.inducedMetric q)
        (C.orientation (IndexTheory.timeFirstOrientation_general g o))).restrictOpen
        (C.cylinderUpperBoundary hab)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro x
  let K := ↥(univ ×ˢ Icc a b : Set (M × ℝ))
  let F := C.cylinderUpperBoundaryDiffeomorph hab
  let y := (F x).val
  let L := mfderiv (𝓡∂ (n+1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) (Subtype.val : K → M × ℝ) y.val
  let ν := outwardNormal (C.inducedMetric q) y
  let α := IndexTheory.timeFirstForm_general (IndexTheory.metricVolumeForm g o)
  let αK := DifferentialForm.pullback (Subtype.val : K → M × ℝ) C.contMDiff_subtype_val α
  obtain ⟨e, he, heo⟩ := IndexTheory.exists_pos_metricOrthonormalBasis g o x (Nat.pos_of_ne_zero (NeZero.ne n))
  let c := e.map (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have hc : c.orientation =
      (IndexTheory.boundaryOrientation (C.inducedMetric q)
        (C.orientation (IndexTheory.timeFirstOrientation_general g o))).orientation y := by
    apply (IndexTheory.boundaryOrientation_basis_iff_of_positive_topFormDensity
      (C.inducedMetric q) (C.orientation (IndexTheory.timeFirstOrientation_general g o)) αK y
      (by
        rw [C.topFormDensity_inclusion]
        exact IndexTheory.topFormDensity_timeFirst_pos_general q g o y.val.val) c).mpr
    have hv : ∀ i, L (boundaryInclusionMfderiv y (c i)) = (e i,0) := by
      intro i
      exact C.cylinderUpperBoundaryDiffeomorph_mfderiv_val hab x (e i)
    have ht : 0 < (L ν).2 := by
      have h := C.cylinder_time_outwardNormal_pos (C.inducedMetric q) y (by rfl)
      have hc' := mfderiv_comp y.val mdifferentiableAt_snd
        (C.contMDiff_subtype_val.mdifferentiableAt (by simp))
      have hs := congrArg (fun A => (A (L ν) : ℝ))
        (mfderiv_snd (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (x := y.val.val))
      have hd := congrArg (fun A => (A ν : ℝ)) hc'
      have heq : (mvfderiv (I := 𝓡∂ (n+1)) (fun z : K => z.val.2) y.val) ν = (L ν).2 :=
        hd.trans hs
      exact heq ▸ h
    have hvec : (fun i => L ((Fin.cons ν (fun j => boundaryInclusionMfderiv y (c j)) : Fin (n+1) → TangentSpace (𝓡∂ (n+1)) y.val) i)) =
        Fin.cons (L ν) (fun i => (e i,0)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact hv j
    change 0 < α y.val.val (fun i => L ((Fin.cons ν
      (fun j => boundaryInclusionMfderiv y (c j)) : Fin (n+1) → TangentSpace (𝓡∂ (n+1)) y.val) i))
    rw [hvec]
    have hv0 : IndexTheory.metricVolumeForm g o x e = 1 := by
      rw [IndexTheory.metricVolumeForm_apply]
      exact IndexTheory.metricVolumeFormAt_apply_basis g o x e he heo
    have heval := IndexTheory.timeFirstForm_apply_cons_spatial_general
      (IndexTheory.metricVolumeForm g o) y.val.val (L ν) e
    have heq : α y.val.val (Fin.cons (L ν) (fun i => (e i,0))) = (L ν).2 :=
      heval.trans ((congrArg (fun r : ℝ => (L ν).2 * r) hv0).trans (mul_one _))
    exact heq.symm ▸ ht
  change Orientation.map (Fin n)
    (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (o.orientation x) = _
  rw [← heo, ← Basis.orientation_map]
  exact hc


/-- With time first in the ambient orientation, the lower boundary face has
exactly the opposite spatial orientation. The auxiliary ambient metric is arbitrary. -/
theorem cylinderLowerBoundaryDiffeomorph_preservesOrientation_general
    (q : SmoothRiemannianMetric ((𝓡 n).prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (g : SmoothRiemannianMetric (𝓡 n) M) (o : ManifoldOrientation (𝓡 n) M n) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    (C.cylinderLowerBoundaryDiffeomorph hab).preservesOrientation o.opposite
      ((IndexTheory.boundaryOrientation (C.inducedMetric q)
        (C.orientation (IndexTheory.timeFirstOrientation_general g o))).restrictOpen
        (C.cylinderLowerBoundary hab)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro x
  let K := ↥(univ ×ˢ Icc a b : Set (M × ℝ))
  let F := C.cylinderLowerBoundaryDiffeomorph hab
  let y := (F x).val
  let L := mfderiv (𝓡∂ (n+1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) (Subtype.val : K → M × ℝ) y.val
  let ν := outwardNormal (C.inducedMetric q) y
  let α := IndexTheory.timeFirstForm_general (IndexTheory.metricVolumeForm g o)
  let αK := DifferentialForm.pullback (Subtype.val : K → M × ℝ) C.contMDiff_subtype_val α
  obtain ⟨e, he, heo⟩ := IndexTheory.exists_pos_metricOrthonormalBasis g o.opposite x (Nat.pos_of_ne_zero (NeZero.ne n))
  let c := e.map (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have hc : c.orientation =
      (IndexTheory.boundaryOrientation (C.inducedMetric q)
        (C.orientation (IndexTheory.timeFirstOrientation_general g o))).orientation y := by
    apply (IndexTheory.boundaryOrientation_basis_iff_of_positive_topFormDensity
      (C.inducedMetric q) (C.orientation (IndexTheory.timeFirstOrientation_general g o)) αK y
      (by
        rw [C.topFormDensity_inclusion]
        exact IndexTheory.topFormDensity_timeFirst_pos_general q g o y.val.val) c).mpr
    have hv : ∀ i, L (boundaryInclusionMfderiv y (c i)) = (e i,0) := by
      intro i
      exact C.cylinderLowerBoundaryDiffeomorph_mfderiv_val hab x (e i)
    have ht : (L ν).2 < 0 := by
      have h := C.cylinder_time_outwardNormal_neg (C.inducedMetric q) y (by rfl)
      have hc' := mfderiv_comp y.val mdifferentiableAt_snd
        (C.contMDiff_subtype_val.mdifferentiableAt (by simp))
      have hs := congrArg (fun A => (A (L ν) : ℝ))
        (mfderiv_snd (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (x := y.val.val))
      have hd := congrArg (fun A => (A ν : ℝ)) hc'
      have heq : (mvfderiv (I := 𝓡∂ (n+1)) (fun z : K => z.val.2) y.val) ν = (L ν).2 :=
        hd.trans hs
      exact heq ▸ h
    have hvec : (fun i => L ((Fin.cons ν (fun j => boundaryInclusionMfderiv y (c j)) : Fin (n+1) → TangentSpace (𝓡∂ (n+1)) y.val) i)) =
        Fin.cons (L ν) (fun i => (e i,0)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact hv j
    change 0 < α y.val.val (fun i => L ((Fin.cons ν
      (fun j => boundaryInclusionMfderiv y (c j)) : Fin (n+1) → TangentSpace (𝓡∂ (n+1)) y.val) i))
    have hvol : IndexTheory.metricVolumeFormAt g o x e = -1 := by
      have h := IndexTheory.metricVolumeFormAt_apply_basis g o.opposite x e he heo
      rw [IndexTheory.metricVolumeFormAt_opposite] at h
      change -(IndexTheory.metricVolumeFormAt g o x e) = 1 at h
      linarith
    rw [hvec]
    have hv0 : IndexTheory.metricVolumeForm g o x e = -1 := by
      rw [IndexTheory.metricVolumeForm_apply]
      exact hvol
    have heval := IndexTheory.timeFirstForm_apply_cons_spatial_general
      (IndexTheory.metricVolumeForm g o) y.val.val (L ν) e
    have heq : α y.val.val (Fin.cons (L ν) (fun i => (e i,0))) = -(L ν).2 :=
      heval.trans ((congrArg (fun r : ℝ => (L ν).2 * r) hv0).trans (mul_neg_one _))
    exact heq.symm ▸ neg_pos.mpr ht
  change Orientation.map (Fin n)
    (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (o.opposite.orientation x) = _
  rw [← heo, ← Basis.orientation_map]
  exact hc

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
end

/-! # The boundary integral of a cylinder is the upper integral minus the lower -/

noncomputable section
open Bundle Manifold Set Module MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {a b : ℝ} (hab : a < b)
  (C : SmoothBoundaryAtlas ((𝓡 n).prod 𝓘(ℝ, ℝ)) (n+1)
    (univ ×ˢ Icc a b : Set (M × ℝ)))

/-- Stokes' cylinder boundary sign, with the actual outward-first orientation.
The form is arbitrary on the boundary; both face parametrizations are the
literal inclusions into the same cylinder. -/
theorem integralTopForm_cylinder_boundary_general
    (q : SmoothRiemannianMetric ((𝓡 n).prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (g : SmoothRiemannianMetric (𝓡 n) M) (o : ManifoldOrientation (𝓡 n) M n) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace ↥(univ ×ˢ Icc a b : Set (M × ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
    let B := BoundaryManifold (𝓡∂ (n+1)) ↥(univ ×ˢ Icc a b : Set (M × ℝ))
    let J := HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))
    let gB := DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric (C.inducedMetric q)
    let oB := IndexTheory.boundaryOrientation (C.inducedMetric q)
      (C.orientation (IndexTheory.timeFirstOrientation_general g o))
    ∀ (β : DifferentialForm J B n),
      IndexTheory.integralTopForm gB oB β =
        IndexTheory.integralTopForm g o
          (DifferentialForm.pullback (C.cylinderUpperBoundaryDiffeomorph hab)
            (C.cylinderUpperBoundaryDiffeomorph hab).contMDiff
            (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)) -
        IndexTheory.integralTopForm g o
          (DifferentialForm.pullback (C.cylinderLowerBoundaryDiffeomorph hab)
            (C.cylinderLowerBoundaryDiffeomorph hab).contMDiff
            (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc a b : Set (M × ℝ))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  dsimp only
  intro β
  let B := BoundaryManifold (𝓡∂ (n+1)) K
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp
    (((𝓡∂ (n+1)).isClosed_boundary (M := K) (n := ∞) (by simp)).isCompact)
  let J := HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))
  let gB := DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric (C.inducedMetric q)
  let oB := IndexTheory.boundaryOrientation (C.inducedMetric q)
    (C.orientation (IndexTheory.timeFirstOrientation_general g o))
  let L := C.cylinderLowerBoundary hab
  let U := C.cylinderUpperBoundary hab
  let _ : SigmaCompactSpace L := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen J L.isOpen)
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen J U.isOpen)
  let _ : MeasurableSpace B := borel B
  let _ : BorelSpace B := ⟨rfl⟩
  have hL := IndexTheory.integralTopForm_pullback g (gB.restrictOpen L)
    (C.cylinderLowerBoundaryDiffeomorph hab) o.opposite (oB.restrictOpen L)
    (C.cylinderLowerBoundaryDiffeomorph_preservesOrientation_general hab q g o)
    (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)
  have hU := IndexTheory.integralTopForm_pullback g (gB.restrictOpen U)
    (C.cylinderUpperBoundaryDiffeomorph hab) o (oB.restrictOpen U)
    (C.cylinderUpperBoundaryDiffeomorph_preservesOrientation_general hab q g o)
    (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)
  rw [IndexTheory.integralTopForm_opposite,
    IndexTheory.integralTopForm_restrictOpen] at hL
  rw [IndexTheory.integralTopForm_restrictOpen] at hU
  have hs : IndexTheory.integralTopForm gB oB β =
      IndexTheory.integralTopFormOn gB oB β L +
      IndexTheory.integralTopFormOn gB oB β U := by
    have hi := IndexTheory.integrable_topFormDensity gB oB β
    have h := setIntegral_union (C.cylinder_boundary_faces_disjoint hab)
      U.isOpen.measurableSet hi.integrableOn hi.integrableOn
    rw [C.cylinder_boundary_faces_cover hab] at h
    simpa only [IndexTheory.integralTopForm, IndexTheory.integralTopFormOn, setIntegral_univ] using h
  rw [hs, ← hL, ← hU]
  ring

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
end

/-! # Stokes formula on a smooth closed cylinder -/

noncomputable section
open Bundle Manifold Set Module MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {a b : ℝ} (hab : a < b)
  (C : SmoothBoundaryAtlas ((𝓡 n).prod 𝓘(ℝ, ℝ)) (n+1)
    (univ ×ˢ Icc a b : Set (M × ℝ)))
  {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [BoundarylessManifold J N]

/-- The integral difference across the two faces of a smooth cylinder is the
integral of the pulled-back exterior derivative, with time-first orientation. -/
theorem integralTopForm_pullback_sub_eq_of_cylinder_general
    (g : SmoothRiemannianMetric (𝓡 n) M) (o : ManifoldOrientation (𝓡 n) M n)
    (η : DifferentialForm J N n) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace ↥(univ ×ˢ Icc a b : Set (M × ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
    ∀ (f : C^∞⟮𝓡∂ (n+1), ↥(univ ×ˢ Icc a b : Set (M × ℝ)); J, N⟯),
      IndexTheory.integralTopForm g o
        (DifferentialForm.pullback (f ∘ C.cylinderSlice b ⟨hab.le,le_rfl⟩)
          (f.contMDiff.comp (C.cylinderSlice b ⟨hab.le,le_rfl⟩).contMDiff) η) -
      IndexTheory.integralTopForm g o
        (DifferentialForm.pullback (f ∘ C.cylinderSlice a ⟨le_rfl,hab.le⟩)
          (f.contMDiff.comp (C.cylinderSlice a ⟨le_rfl,hab.le⟩).contMDiff) η) =
      IndexTheory.integralTopForm (C.inducedMetric (g.prod (euclideanMetric (E := ℝ))))
        (C.orientation (IndexTheory.timeFirstOrientation_general g o))
        (DifferentialForm.pullback f f.contMDiff (DifferentialForm.exteriorDerivative η)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc a b : Set (M × ℝ))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  dsimp only
  intro f
  let q := g.prod (euclideanMetric (E := ℝ))
  let oK := C.orientation (IndexTheory.timeFirstOrientation_general g o)
  let α := DifferentialForm.pullback f f.contMDiff η
  have hStokes := IndexTheory.integralTopForm_eq_boundary_of_exteriorDerivativeAtInterior
    (C.inducedMetric q) oK α
    (DifferentialForm.pullback f f.contMDiff (DifferentialForm.exteriorDerivative η)) (by
      intro x hx
      exact DifferentialForm.exteriorDerivativeAtInterior_pullback f f.contMDiff η x hx)
  rw [C.integralTopForm_cylinder_boundary_general hab q g o] at hStokes
  have hU : DifferentialForm.pullback (C.cylinderUpperBoundaryDiffeomorph hab)
        (C.cylinderUpperBoundaryDiffeomorph hab).contMDiff
        (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val
          (DifferentialForm.pullback (boundaryInclusion (𝓡∂ (n+1)) K) boundaryInclusion_contMDiff α)) =
      DifferentialForm.pullback (f ∘ C.cylinderSlice b ⟨hab.le,le_rfl⟩)
        (f.contMDiff.comp (C.cylinderSlice b ⟨hab.le,le_rfl⟩).contMDiff) η := by
    simp only [α, ← DifferentialForm.pullback_comp]
    rfl
  have hL : DifferentialForm.pullback (C.cylinderLowerBoundaryDiffeomorph hab)
        (C.cylinderLowerBoundaryDiffeomorph hab).contMDiff
        (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val
          (DifferentialForm.pullback (boundaryInclusion (𝓡∂ (n+1)) K) boundaryInclusion_contMDiff α)) =
      DifferentialForm.pullback (f ∘ C.cylinderSlice a ⟨le_rfl,hab.le⟩)
        (f.contMDiff.comp (C.cylinderSlice a ⟨le_rfl,hab.le⟩).contMDiff) η := by
    simp only [α, ← DifferentialForm.pullback_comp]
    rfl
  rw [hU,hL] at hStokes
  exact hStokes.symm

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
end

/-! # Homotopy invariance of integrals of closed spatial forms

The homotopy is smooth on the actual closed cylinder. No extension to all real
times or independently supplied boundary-orientation assertion is required.
-/

noncomputable section
open Bundle Manifold Set Module MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {a b : ℝ} (hab : a < b)
  (C : SmoothBoundaryAtlas ((𝓡 n).prod 𝓘(ℝ, ℝ)) (n+1)
    (univ ×ˢ Icc a b : Set (M × ℝ)))
  {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [BoundarylessManifold J N]

/-- A smooth homotopy through a closed cylinder preserves the integral of a
closed spatial form on a compact oriented manifold. -/
theorem integralTopForm_pullback_eq_of_closed_cylinder_general
    (g : SmoothRiemannianMetric (𝓡 n) M) (o : ManifoldOrientation (𝓡 n) M n)
    (η : DifferentialForm J N n) (hη : DifferentialForm.exteriorDerivative η = 0) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (f : C^∞⟮𝓡∂ (n+1), ↥(univ ×ˢ Icc a b : Set (M × ℝ)); J, N⟯),
      IndexTheory.integralTopForm g o
        (DifferentialForm.pullback (f ∘ C.cylinderSlice b ⟨hab.le,le_rfl⟩)
          (f.contMDiff.comp (C.cylinderSlice b ⟨hab.le,le_rfl⟩).contMDiff) η) =
      IndexTheory.integralTopForm g o
        (DifferentialForm.pullback (f ∘ C.cylinderSlice a ⟨le_rfl,hab.le⟩)
          (f.contMDiff.comp (C.cylinderSlice a ⟨le_rfl,hab.le⟩).contMDiff) η) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc a b : Set (M × ℝ))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  dsimp only
  intro f
  let q := g.prod (euclideanMetric (E := ℝ))
  let oK := C.orientation (IndexTheory.timeFirstOrientation_general g o)
  let α := DifferentialForm.pullback f f.contMDiff η
  have hStokes := IndexTheory.integralTopForm_eq_boundary_of_exteriorDerivativeAtInterior
    (C.inducedMetric q) oK α (0 : DifferentialForm (𝓡∂ (n+1)) K (n+1)) (by
      intro x hx
      rw [← DifferentialForm.exteriorDerivativeAtInterior_pullback f f.contMDiff η x hx, hη]
      rw [DifferentialForm.pullback_apply]
      rfl)
  rw [IndexTheory.integralTopForm_zero,
    C.integralTopForm_cylinder_boundary_general hab q g o] at hStokes
  have hU : DifferentialForm.pullback (C.cylinderUpperBoundaryDiffeomorph hab)
        (C.cylinderUpperBoundaryDiffeomorph hab).contMDiff
        (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val
          (DifferentialForm.pullback (boundaryInclusion (𝓡∂ (n+1)) K) boundaryInclusion_contMDiff α)) =
      DifferentialForm.pullback (f ∘ C.cylinderSlice b ⟨hab.le,le_rfl⟩)
        (f.contMDiff.comp (C.cylinderSlice b ⟨hab.le,le_rfl⟩).contMDiff) η := by
    simp only [α, ← DifferentialForm.pullback_comp]
    rfl
  have hL : DifferentialForm.pullback (C.cylinderLowerBoundaryDiffeomorph hab)
        (C.cylinderLowerBoundaryDiffeomorph hab).contMDiff
        (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val
          (DifferentialForm.pullback (boundaryInclusion (𝓡∂ (n+1)) K) boundaryInclusion_contMDiff α)) =
      DifferentialForm.pullback (f ∘ C.cylinderSlice a ⟨le_rfl,hab.le⟩)
        (f.contMDiff.comp (C.cylinderSlice a ⟨le_rfl,hab.le⟩).contMDiff) η := by
    simp only [α, ← DifferentialForm.pullback_comp]
    rfl
  rw [hU,hL] at hStokes
  exact sub_eq_zero.mp hStokes.symm

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
end

/-! # Homotopy invariance from a neighborhood of a closed cylinder -/
noncomputable section
open Set Manifold Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry
namespace IndexTheory
variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [BoundarylessManifold J N]

/-- A homotopy smooth on a neighborhood of the closed time interval preserves
closed-form integrals. Only the actual time cylinder must lie in that neighborhood. -/
theorem integralTopForm_pullback_eq_of_open_cylinder_general
    (g : SmoothRiemannianMetric (𝓡 n) M) (o : ManifoldOrientation (𝓡 n) M n)
    (η : DifferentialForm J N n) (hη : DifferentialForm.exteriorDerivative η = 0)
    (f₀ f₁ : C^∞⟮𝓡 n, M; J, N⟯)
    {h : ℝ × M → N} {U : Set (ℝ × M)}
    (hU : Icc (0 : ℝ) 1 ×ˢ univ ⊆ U)
    (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) J ∞ h U)
    (h₀ : ∀ x, h (0,x) = f₀ x) (h₁ : ∀ x, h (1,x) = f₁ x) :
    integralTopForm g o (DifferentialForm.pullback f₁ f₁.contMDiff η) =
      integralTopForm g o (DifferentialForm.pullback f₀ f₀.contMDiff η) := by
  let C := Topology.cylinderBoundaryAtlas (n := n) (M := M) (a := (0:ℝ)) (b := 1) zero_lt_one
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc (0 : ℝ) 1 : Set (M × ℝ))
  have hs : ContMDiff (𝓡∂ (n+1)) (𝓘(ℝ,ℝ).prod (𝓡 n)) ∞
      (fun p : K => (p.val.2,p.val.1)) :=
    (contMDiff_snd.comp C.contMDiff_subtype_val).prodMk
      (contMDiff_fst.comp C.contMDiff_subtype_val)
  let Hc : C^∞⟮𝓡∂ (n+1), K; J, N⟯ := ⟨fun p => h (p.val.2,p.val.1),
    hh.comp_contMDiff hs (fun p => hU ⟨p.property.2,mem_univ _⟩)⟩
  have heq := C.integralTopForm_pullback_eq_of_closed_cylinder_general zero_lt_one g o η hη Hc
  have hupper : Hc ∘ C.cylinderSlice 1 ⟨zero_le_one,le_rfl⟩ = f₁ := by
    funext x
    exact h₁ x
  have hlower : Hc ∘ C.cylinderSlice 0 ⟨le_rfl,zero_le_one⟩ = f₀ := by
    funext x
    exact h₀ x
  simpa only [hupper,hlower] using heq

end IndexTheory
end

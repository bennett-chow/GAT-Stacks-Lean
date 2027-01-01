import IndexTheory.Topology.BoundaryCylinderDiffeomorph
import IndexTheory.Integration.ProductVolume4
import IndexTheory.Integration.MetricVolumeBasisOrientation
import IndexTheory.Integration.BoundaryVolumeForm
import IndexTheory.Integration.SmoothDomainMetric

/-! # Boundary orientation under a cylinder parametrization -/
noncomputable section
open Bundle Set Manifold Module Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {M L : Type*}
  [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {K : Set M}

private theorem timeFirstForm_apply_pos_of_basis_orientation
    (g : SmoothRiemannianMetric (𝓡 3) L) (o : ManifoldOrientation (𝓡 3) L 3)
    (z : L × ℝ)
    (b : Basis (Fin 4) ℝ (TangentSpace ((𝓡 3).prod 𝓘(ℝ)) z))
    (hb : b.orientation = (IndexTheory.timeFirstOrientation g o).orientation z) :
    0 < IndexTheory.timeFirstForm (IndexTheory.metricVolumeForm g o) z b := by
  unfold IndexTheory.timeFirstOrientation at hb
  exact (DifferentialGeometry.DifferentialForm.basis_orientation_eq_iff _ _ _ z b).mp hb

/-- A positive cylinder parametrization preserves the outward-first boundary
orientation whenever the actual outward normal has positive radial component.
The radial sign is a separate geometric condition in this general engine. -/
theorem boundaryDiffeomorph_preservesOrientation_of_cylinder_radial_pos
    (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (gL : SmoothRiemannianMetric (𝓡 3) L) (oL : ManifoldOrientation (𝓡 3) L 3)
    (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (L × ℝ) M ∞)
    (R : ℝ) (hsource : ∀ z : L, (z,R) ∈ p.source)
    (hpos : ∀ z : L, Orientation.map (Fin 4)
      ((p.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ (hsource z)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((IndexTheory.timeFirstOrientation gL oL).orientation (z,R)) = o.orientation (p (z,R))) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ F : L ≃ₘ⟮𝓡 3, HasSmoothBoundary.boundaryModel (𝓡∂ 4)⟯ BoundaryManifold (𝓡∂ 4) K,
      (∀ z, (F z).val.val = p (z,R)) →
      (∀ z, 0 < (mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) p.symm (F z).val.val
        (mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : K → M) (F z).val
          (outwardNormal (C.inducedMetric g) (F z)))).2) →
      F.preservesOrientation oL (IndexTheory.boundaryOrientation (C.inducedMetric g) (C.orientation o)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro F hF hnormal z
  let JB := HasSmoothBoundary.boundaryModel (𝓡∂ 4)
  let y := F z
  let A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : K → M) y.val
  let ν := A (outwardNormal (C.inducedMetric g) y)
  let P := (p.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ (hsource z)).mfderivToContinuousLinearEquiv (by simp)
  have hyt : y.val.val ∈ p.target := by
    rw [show y.val.val = p (z,R) from hF z]
    exact p.map_source (hsource z)
  let Q := (p.symm.isLocalDiffeomorphAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) ∞ hyt).mfderivToContinuousLinearEquiv (by simp)
  have hQP : p.symm y.val.val = (z,R) := by
    rw [show y.val.val = p (z,R) from hF z]
    exact p.left_inv (hsource z)
  have hPQ (v : EuclideanSpace ℝ (Fin 4)) : P (Q v) = v := by
    have he : (p ∘ p.symm : M → M) =ᶠ[𝓝 y.val.val] id := by
      filter_upwards [p.open_target.mem_nhds hyt] with w hw
      exact p.right_inv hw
    have hc := mfderiv_comp y.val.val (p.mdifferentiableAt (by simp) (p.map_target hyt))
      (p.symm.mdifferentiableAt (by simp) hyt)
    change mfderiv (𝓡 4) (𝓡 4) (p ∘ p.symm) y.val.val = _ at hc
    rw [he.mfderiv_eq,mfderiv_id] at hc
    have hv := congrArg (fun T => T v) hc
    change v = (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) p (p.symm y.val.val)) (Q v) at hv
    rw [hQP] at hv
    exact hv.symm
  obtain ⟨b,hb,hbo⟩ := IndexTheory.exists_pos_metricOrthonormalBasis gL oL z (by decide)
  let c := b.map (F.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv
  have hcoord (v : TangentSpace (𝓡 3) z) :
      Q (A (boundaryInclusionMfderiv y (mfderiv (𝓡 3) JB F z v))) = (v,0) := by
    let B : BoundaryManifold (𝓡∂ 4) K → M := fun w => w.val.val
    have hBs : ContMDiff JB (𝓡 4) ∞ B :=
      C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff
    have hInc := mfderiv_comp y (C.contMDiff_subtype_val.mdifferentiableAt (by simp))
      (boundaryInclusion_contMDiff.mdifferentiableAt (by simp))
    change mfderiv JB (𝓡 4) B y = _ at hInc
    have he : (p.symm ∘ (B ∘ F) : L → L × ℝ) = fun w => (w,R) := by
      funext w
      change p.symm (F w).val.val = (w,R)
      rw [hF w]
      exact p.left_inv (hsource w)
    have hc := mfderiv_comp z (p.symm.mdifferentiableAt (by simp) hyt)
      ((hBs.comp F.contMDiff).mdifferentiableAt (by simp))
    rw [he,mfderiv_comp z (hBs.mdifferentiableAt (by simp))
      (F.contMDiff.mdifferentiableAt (by simp)),hInc] at hc
    have hv := congrArg (fun T => T v) hc
    erw [mfderiv_prodMk (mdifferentiableAt_id) (mdifferentiableAt_const),
      mfderiv_id,mfderiv_const] at hv
    exact hv.symm
  let α := (IndexTheory.metricVolumeFormAt g o (p (z,R))).compContinuousLinearMap P.toContinuousLinearMap
  let β := IndexTheory.timeFirstForm (IndexTheory.metricVolumeForm gL oL)
  let B := ((IndexTheory.timeFirstOrientation gL oL).orientation (z,R)).someBasis (by
    change 4 = finrank ℝ ((EuclideanSpace ℝ (Fin 3)) × ℝ)
    simp [Module.finrank_prod])
  have hBo : B.orientation = (IndexTheory.timeFirstOrientation gL oL).orientation (z,R) :=
    Orientation.someBasis_orientation _ _
  have hβ : 0 < β (z,R) B := timeFirstForm_apply_pos_of_basis_orientation gL oL (z,R) B hBo
  have hα : 0 < α B := by
    apply (IndexTheory.metricVolumeFormAt_apply_basis_pos_iff g o (p (z,R)) (B.map P.toLinearEquiv)).mpr
    rw [Basis.orientation_map,hBo]
    exact hpos z
  let v : Fin 4 → TangentSpace ((𝓡 3).prod 𝓘(ℝ)) (z,R) :=
    Fin.cons (Q ν) (fun i => (b i,0))
  have hβv : 0 < β (z,R) v := by
    have he : IndexTheory.metricVolumeForm gL oL z b = 1 := by
      rw [IndexTheory.metricVolumeForm_apply]
      exact IndexTheory.metricVolumeFormAt_apply_basis gL oL z b hb hbo
    have heval := IndexTheory.timeFirstForm_apply_cons_spatial
      (IndexTheory.metricVolumeForm gL oL) (z,R) (Q ν) b
    have heq : β (z,R) v = (Q ν).2 :=
      heval.trans ((congrArg (fun t : ℝ => (Q ν).2 * t) he).trans (mul_one _))
    exact heq.symm ▸ hnormal z
  have hdet : 0 < B.det v := by
    have he := congrArg (fun T => T v) ((β (z,R)).toAlternatingMap.eq_smul_basis_det B)
    change β (z,R) v = β (z,R) B * B.det v at he
    rw [he] at hβv
    exact (mul_pos_iff_of_pos_left hβ).mp hβv
  have hαv : 0 < α v := by
    have he := congrArg (fun T => T v) (α.toAlternatingMap.eq_smul_basis_det B)
    change α v = α B * B.det v at he
    rw [he]
    exact mul_pos hα hdet
  have hc : c.orientation =
      (IndexTheory.boundaryOrientation (C.inducedMetric g) (C.orientation o)).orientation y := by
    apply (IndexTheory.boundaryOrientation_basis_iff (C.inducedMetric g) (C.orientation o) y c).mpr
    have he := congrArg (fun T => T (Fin.cons (outwardNormal (C.inducedMetric g) y)
      (fun i => boundaryInclusionMfderiv y (c i)))) (C.volumeFormAt_inclusion g o y.val)
    change 0 < IndexTheory.metricVolumeFormAt (C.inducedMetric g) (C.orientation o) y.val
      (Fin.cons (outwardNormal (C.inducedMetric g) y)
        (fun i => boundaryInclusionMfderiv y (c i)))
    rw [← he]
    change 0 < IndexTheory.metricVolumeFormAt g o y.val.val
      (fun i => A ((Fin.cons (outwardNormal (C.inducedMetric g) y)
        (fun j => boundaryInclusionMfderiv y (c j)) : Fin 4 → _) i))
    have hvec : (fun i => A ((Fin.cons (outwardNormal (C.inducedMetric g) y)
        (fun j => boundaryInclusionMfderiv y (c j)) : Fin 4 → _) i)) = fun i => P (v i) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (hPQ ν).symm
      · exact (hPQ _).symm.trans (congrArg P (hcoord (b j)))
    rw [hvec,show y.val.val = p (z,R) from hF z]
    exact hαv
  change Orientation.map (Fin 3) (F.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv
    (oL.orientation z) = _
  rw [← hbo,← Basis.orientation_map]
  exact hc

end DifferentialGeometry.Topology.SmoothBoundaryAtlas

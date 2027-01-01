import IndexTheory.Geometry.ExteriorCollarNormal
import IndexTheory.Topology.BoundaryCylinderOrientation

/-! # Outward-first orientation on actual collar truncations -/
noncomputable section
open Bundle Set Manifold Module Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace IndexTheory
variable {M L : Type*}
  [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {K : Set M}

/-- The actual radial slice has the link's orientation as the boundary of the
actual truncation. Its normal sign follows from the same radius sublevel and
positive gradient, rather than being supplied as an extra premise. -/
theorem exists_oriented_boundaryDiffeomorph_exteriorCollarTruncation
    (hK : IsClosed K) (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (L × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (hp : ∀ (z : L) (r : ℝ) (hr : 0 < r),
      p (z, r) = (e (z, ⟨r, by exact hr.le⟩) : M))
    {R : ℝ} (hR : 0 < R)
    (C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e R))
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (gL : SmoothRiemannianMetric (𝓡 3) L) (oL : ManifoldOrientation (𝓡 3) L 3)
    (hpos : ∀ z : L, Orientation.map (Fin 4)
      ((p.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (hsource (show (z,R) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ z,hR⟩))).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation gL oL).orientation (z,R)) = o.orientation (p (z,R))) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∃ F : L ≃ₘ⟮𝓡 3, HasSmoothBoundary.boundaryModel (𝓡∂ 4)⟯
        BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e R),
      (∀ z, (F z).val.val = p (z,R)) ∧
      (∀ x, F.symm x = (p.symm x.val.val).1) ∧
      F.preservesOrientation oL (boundaryOrientation (C.inducedMetric g) (C.orientation o)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  have hc := isClosed_exteriorCollarTruncation hK e hzero hR.le
  have hs (z : L) : (z,R) ∈ p.source := hsource ⟨mem_univ z,hR⟩
  have hfrontier : frontier (exteriorCollarTruncation e R) =
      range (fun z : L => p (z,R)) := by
    rw [frontier_exteriorCollarTruncation hK e hzero hR]
    congr 1
    funext z
    exact (hp z R hR).symm
  let F := C.boundaryDiffeomorphOfCylinder hc p R hs hfrontier
  have hF (z : L) : (F z).val.val = p (z,R) := rfl
  refine ⟨F,hF,fun x => rfl,?_⟩
  apply C.boundaryDiffeomorph_preservesOrientation_of_cylinder_radial_pos
    g o gL oL p R hs hpos F hF
  intro z
  have hν := inclusion_outwardNormal_exteriorCollarTruncation hK e hzero p hsource hp hR C g (F z)
  have hjet := mfderiv_exteriorCollarRadius e hzero p hsource hp z hR
  have hgrad : 0 < normGradSqFun g (exteriorCollarRadius e) (p (z,R)) :=
    lt_of_le_of_ne (normGradSqFun_nonneg g (exteriorCollarRadius e) (p (z,R)))
      (Ne.symm (mt normGradSqFun_eq_zero_iff.mp hjet.2.2))
  rw [hν]
  change 0 < (mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) p.symm (p (z,R))
    (levelSetOutwardNormal g (exteriorCollarRadius e) (p (z,R)))).2
  have he := congrArg (fun A => A (levelSetOutwardNormal g (exteriorCollarRadius e) (p (z,R)))) hjet.2.1
  have hd := mvfderiv_levelSetOutwardNormal g (exteriorCollarRadius e) (p (z,R))
  change (mfderiv (𝓡 4) 𝓘(ℝ) (exteriorCollarRadius e) (p (z,R))
    (levelSetOutwardNormal g (exteriorCollarRadius e) (p (z,R)))) = _ at hd
  rw [he] at hd
  change (mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) p.symm (p (z,R))
    (levelSetOutwardNormal g (exteriorCollarRadius e) (p (z,R)))).2 = _ at hd
  exact hd.symm ▸ Real.sqrt_pos.mpr hgrad

end IndexTheory

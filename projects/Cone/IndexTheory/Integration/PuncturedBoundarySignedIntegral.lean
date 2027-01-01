import IndexTheory.Integration.PuncturedBoundaryIntegral
import IndexTheory.Integration.PuncturedOuterIntegral
import IndexTheory.Integration.PuncturedInnerIntegral

/-! # The signed boundary integral of a domain punctured by positive chart balls -/

noncomputable section
open Set Metric Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} {A M : Type*} [Fintype A] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] {K : Set M}

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- The actual punctured boundary integral is its unchanged outer integral
minus the sum of the integrals over the positively oriented coordinate spheres.
All pieces, maps, signs and integrability follow from the compact domain and
its disjoint buffered positive ball charts. -/
theorem integralTopForm_punctured_boundary_eq_outer_sub_sum
    (hn : 1 ≤ n) (C : SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K)
    (hK : IsCompact K)
    (c : A → BallChart (n+1) (𝓡 (n+1)) M)
    (hdisj : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2)
      ((c b).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2))
    (hinside : ∀ a, (c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1
      ⊆ interior K)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M)
    (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (hpos : ∀ (a : A) (z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1),
      Orientation.map (Fin (n+1))
        (((c a).chart.isLocalDiffeomorphAt (𝓡 (n+1)) (𝓡 (n+1)) ∞
          ((c a).sphere_subset_source z.property)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation = o.orientation ((c a).chart z.val))
    (σ : SmoothRiemannianMetric (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) :
    let _ : NeZero n := ⟨by omega⟩
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let P := K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    let _ : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_punctureBalls hK c)
    let B := BoundaryManifold (𝓡∂ (n+1)) P
    let J := HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))
    let gB := DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric
      (D.inducedMetric g)
    let oB := IndexTheory.boundaryOrientation (D.inducedMetric g) (D.orientation o)
    ∀ β : DifferentialForm J B n,
      IndexTheory.integralTopForm gB oB β =
        IndexTheory.integralTopForm
          (DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric
            (C.inducedMetric g))
          (IndexTheory.boundaryOrientation (C.inducedMetric g) (C.orientation o))
          (DifferentialForm.pullback (C.puncturedOuterBoundaryDiffeomorph hK.isClosed c hdisj hinside)
            (C.puncturedOuterBoundaryDiffeomorph hK.isClosed c hdisj hinside).contMDiff
            (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)) -
        ∑ a, IndexTheory.integralTopForm σ (sphereOrientation n hn)
          (DifferentialForm.pullback (C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a)
            (C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a).contMDiff
            (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)) := by
  let _ : NeZero n := ⟨by omega⟩
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let P := K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  let _ := D.isManifold
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_punctureBalls hK c)
  dsimp only
  intro β
  rw [C.integralTopForm_punctured_boundary hK c hdisj hinside g o β, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some]
  rw [C.integralTopForm_punctured_outer_boundary hK c hdisj hinside g o β]
  simp_rw [C.integralTopForm_punctured_inner_boundary hn hK c hdisj hinside g o _ (hpos _) σ β]
  rw [Finset.sum_neg_distrib, sub_eq_add_neg]

end DifferentialGeometry.Topology.SmoothBoundaryAtlas

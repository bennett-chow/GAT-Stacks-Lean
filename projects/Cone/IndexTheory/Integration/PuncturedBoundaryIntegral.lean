import IndexTheory.Topology.PuncturedBoundaryPieces
import IndexTheory.Topology.BoundaryFrontierHomeomorph
import IndexTheory.Integration.SmoothDomainMetric
import IndexTheory.Integration.BoundaryVolumeForm
import IndexTheory.Integration.TopFormIntegral

/-! # Integral decomposition on the actual punctured boundary -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} [NeZero n] {A M : Type*} [Fintype A] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] {K : Set M}

/-- Every smooth top form on the boundary of the literal punctured domain
integrates as the sum over its actual outer frontier and actual inner spheres.
The decomposition, disjointness and integrability are consequences of the
compact domain and its buffered coordinate balls. -/
theorem integralTopForm_punctured_boundary
    (C : SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K) (hK : IsCompact K)
    (c : A → BallChart (n+1) (𝓡 (n+1)) M)
    (hdisj : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2)
      ((c b).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2))
    (hinside : ∀ a, (c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1
      ⊆ interior K)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M)
    (o : ManifoldOrientation (𝓡 (n+1)) M (n+1)) :
    let P := K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    let _ : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_punctureBalls hK c)
    let B := BoundaryManifold (𝓡∂ (n+1)) P
    let J := HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))
    let gB := DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric (D.inducedMetric g)
    let oB := IndexTheory.boundaryOrientation (D.inducedMetric g) (D.orientation o)
    ∀ β : DifferentialForm J B n,
      IndexTheory.integralTopForm gB oB β =
        ∑ i : Option A, IndexTheory.integralTopFormOn gB oB β
          {x : B | x.val.val ∈ i.elim (frontier K) (fun a =>
            (c a).chart '' sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)} := by
  classical
  let P := K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  let _ := D.isManifold
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_punctureBalls hK c)
  dsimp only
  intro β
  let B := BoundaryManifold (𝓡∂ (n+1)) P
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp
    (((𝓡∂ (n+1)).isClosed_boundary (M := P) (n := ∞) (by simp)).isCompact)
  let _ : MeasurableSpace B := borel B
  let _ : BorelSpace B := ⟨rfl⟩
  let gB := DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric (D.inducedMetric g)
  let oB := IndexTheory.boundaryOrientation (D.inducedMetric g) (D.orientation o)
  let s : Option A → Set B := fun i => {x | x.val.val ∈ i.elim (frontier K)
    (fun a => (c a).chart '' sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)}
  let e := D.boundaryFrontierHomeomorph (isCompact_punctureBalls hK c).isClosed
  have hs (i : Option A) : IsClopen (s i) :=
    (BallChart.isClopen_punctured_frontier_piece hK.isClosed c hdisj hinside i).preimage e.continuous
  have hd : Pairwise fun i j => Disjoint (s i) (s j) := by
    intro i j hij
    exact (BallChart.pairwise_disjoint_punctured_frontier_pieces c hdisj hinside hij).preimage
      (fun x : B => x.val.val)
  have hc : (⋃ i, s i) = univ := by
    apply eq_univ_of_forall
    intro x
    have hx := (e x).property
    simp only [BallChart.frontier_punctured_domain hK.isClosed c hdisj hinside] at hx
    rcases hx with hx | hx
    · exact mem_iUnion.mpr ⟨none,hx⟩
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨some a,ha⟩
  have hi := IndexTheory.integrable_topFormDensity gB oB β
  have h := IndexTheory.integralTopFormOn_biUnion_finset gB oB Finset.univ β s
    (fun i _ => (hs i).isClosed.measurableSet)
    (fun i _ j _ hij => hd hij) (fun _ _ => hi.integrableOn)
  simpa only [Finset.mem_univ,iUnion_true,hc,IndexTheory.integralTopFormOn,
    IndexTheory.integralTopForm,setIntegral_univ] using h

end DifferentialGeometry.Topology.SmoothBoundaryAtlas

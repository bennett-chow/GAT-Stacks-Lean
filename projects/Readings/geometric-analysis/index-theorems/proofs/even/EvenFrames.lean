import ChernIntegral
import Transgression

/-! Chern–Gauss–Bonnet by moving frames, with the angular form, its derivative
and its fiber normalization all supplied by the metric construction. -/
noncomputable section
open Bundle Manifold Set Metric Module
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace IndexTheory.EvenRank
variable {n : ℕ} [NeZero n]
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M]
private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- On a closed oriented Riemannian manifold of dimension 2m > 0, the integral
of the normalized Euler Pfaffian equals the rational Euler characteristic. -/
theorem moving_frames_closed [CompactSpace M] {m : ℕ} (hd : n+1 = 2*m)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1)) :
    Homology.finiteHomologyType ℚ (TopCat.of M) ∧
      integralTopForm g o (euler m g o) =
        (Homology.eulerChar ℚ (TopCat.of M) : ℝ) :=
  cgb_closed_of_transgression hd g o (angular_transgression hd g o)

/-- On a compact domain with smooth boundary, add the integral of the angular
form pulled back by the outward unit normal. -/
theorem moving_frames_domain [SigmaCompactSpace M] {K : Set M} {m : ℕ} (hd : n+1 = 2*m)
    (C : Topology.SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K) (hK : IsCompact K)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1)) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    Homology.finiteHomologyType ℚ (TopCat.of K) ∧
      (Homology.eulerChar ℚ (TopCat.of K) : ℝ) =
      integralTopFormOn g o (euler m g o) K +
      integralTopForm (inducedMetric (C.inducedMetric g))
        (boundaryOrientation (C.inducedMetric g) (C.orientation o))
        (DifferentialForm.pullback (C.outwardUnitNormalMap g)
          (C.outwardUnitNormalMap g).contMDiff (angular m g o)) :=
  cgb_domain_of_transgression hd C hK g o (angular_transgression hd g o)

end IndexTheory.EvenRank

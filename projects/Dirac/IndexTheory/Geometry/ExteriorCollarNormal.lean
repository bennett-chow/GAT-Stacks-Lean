import IndexTheory.Topology.ExteriorCollarFrontier
import IndexTheory.Topology.ExteriorCollarRadiusSmooth
import IndexTheory.Topology.BoundaryFrontierHomeomorph
import IndexTheory.Geometry.SmoothDomainLevelNormal

/-! # The actual outward normal of a coordinate truncation -/
noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace IndexTheory
variable {n : ℕ} {M L : Type*}
  [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin n)) L]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] {K : Set M}

/-- The actual outward unit normal is the positive normalized gradient of the
actual collar radius. Its sign is derived from the truncation sublevel relation. -/
theorem inclusion_outwardNormal_exteriorCollarTruncation
    (hK : IsClosed K) (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (p : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (L × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (hp : ∀ (z : L) (r : ℝ) (hr : 0 < r),
      p (z, r) = (e (z, ⟨r, by exact hr.le⟩) : M))
    {R : ℝ} (hR : 0 < R)
    (C : Topology.SmoothBoundaryAtlas (𝓡 (n + 1)) (n + 1) (exteriorCollarTruncation e R))
    (g : SmoothRiemannianMetric (𝓡 (n + 1)) M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ x : BoundaryManifold (𝓡∂ (n + 1)) (exteriorCollarTruncation e R),
      mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1))
        (Subtype.val : exteriorCollarTruncation e R → M) x.val
        (outwardNormal (C.inducedMetric g) x) =
        levelSetOutwardNormal g (exteriorCollarRadius e) x.val.val := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro x
  have hc := isClosed_exteriorCollarTruncation hK e hzero hR.le
  have hx := (C.boundaryFrontierHomeomorph hc x).property
  change x.val.val ∈ frontier (exteriorCollarTruncation e R) at hx
  rw [frontier_exteriorCollarTruncation hK e hzero hR] at hx
  obtain ⟨z, hz⟩ := hx
  have hpoint : p (z, R) = x.val.val := (hp z R hR).trans hz
  have hjet := mfderiv_exteriorCollarRadius e hzero p hsource hp z hR
  rw [hpoint] at hjet
  have hrad : exteriorCollarRadius e x.val.val = R := by
    rw [← hz, exteriorCollarRadius_apply e hzero]
  have hmax : IsLocalMax
      ((exteriorCollarRadius e) ∘ (Subtype.val : exteriorCollarTruncation e R → M)) x.val := by
    apply Filter.Eventually.of_forall
    intro y
    change exteriorCollarRadius e y.val ≤ exteriorCollarRadius e x.val.val
    rw [hrad]
    exact (congrArg (fun S : Set M => y.val ∈ S)
      (exteriorCollarTruncation_eq_radius_sublevel e hzero hR.le)).mp y.property
  exact C.inclusion_outwardNormal_eq_levelSetOutwardNormal g x
    (exteriorCollarRadius e) hjet.1 hjet.2.2 hmax

end IndexTheory

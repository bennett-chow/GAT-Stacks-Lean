import IndexTheory.Geometry.SmoothSubdomainFieldLift
import IndexTheory.Geometry.AngularOutwardField
import IndexTheory.Integration.PuncturedOuterIntegral

/-! # The actual punctured field has the outward-normal outer boundary term -/
noncomputable section
open Bundle Manifold Set Metric
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace IndexTheory.AngularForm
variable {A M : Type} [Finite A] [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {K : Set M}

/-- Removing only interior balls on whose complement the given field is
nonzero preserves its actual outer angular term, which equals the normal
boundary term when the original field points outward. -/
theorem integral_four_punctured_field_outer_eq_normal
    (C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (c : A → Topology.BallChart 4 (𝓡 4) M)
    (hdisj : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : Euclidean4) 2)
      ((c b).chart '' closedBall (0 : Euclidean4) 2))
    (hinside : ∀ a, (c a).chart '' closedBall (0 : Euclidean4) 1 ⊆ interior K) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let P := K \ ⋃ a, (c a).chart '' ball (0 : Euclidean4) 1
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    let _ : CompactSpace P := isCompact_iff_compactSpace.mp (Topology.SmoothBoundaryAtlas.isCompact_punctureBalls hK c)
    ∀ (V : (x : K) → TangentSpace (𝓡∂ 4) x)
      (hV : ContMDiff (𝓡∂ 4) (𝓡∂ 4).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ 4) K)))
      (_ : ∀ x, (𝓡∂ 4).IsBoundaryPoint x →
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) (V x) < 0)
      (hne : ∀ x : P, V ⟨x.val,x.property.1⟩ ≠ 0),
    let u := C.normalizedSubdomainField D sdiff_subset g V hV hne
    integralTopFormOn (inducedMetric (D.inducedMetric g))
      (boundaryOrientation (D.inducedMetric g) (D.orientation o))
      (DifferentialForm.pullback (u ∘ boundaryInclusion (𝓡∂ 4) P)
        (u.contMDiff.comp boundaryInclusion_contMDiff) (four g o))
      {x : BoundaryManifold (𝓡∂ 4) P | x.val.val ∈ frontier K} =
    integralTopForm (inducedMetric (C.inducedMetric g))
      (boundaryOrientation (C.inducedMetric g) (C.orientation o))
      (DifferentialForm.pullback (C.outwardUnitNormalMap g)
        (C.outwardUnitNormalMap g).contMDiff (four g o)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let P := K \ ⋃ a, (c a).chart '' ball (0 : Euclidean4) 1
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  let _ := D.isManifold
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp (Topology.SmoothBoundaryAtlas.isCompact_punctureBalls hK c)
  dsimp only
  intro V hV hout hne
  rw [C.integralTopForm_punctured_outer_boundary hK c hdisj hinside g o]
  rw [← DifferentialForm.pullback_comp,← DifferentialForm.pullback_comp]
  exact integral_four_outwardField_eq_normal C hK g o V hV hout

end IndexTheory.AngularForm

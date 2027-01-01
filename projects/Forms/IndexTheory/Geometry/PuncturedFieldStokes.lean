import IndexTheory.Geometry.PuncturedFieldOuterBoundary
import IndexTheory.Geometry.AngularSectionStokes
import IndexTheory.Integration.PuncturedBoundarySignedIntegral

/-! # Stokes for the same outward field on a punctured compact domain -/

noncomputable section
open Bundle Manifold Set Metric
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace IndexTheory.AngularForm
variable {A M : Type} [Fintype A] [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] {K : Set M}
private local instance : Fact (Module.finrank ℝ Euclidean4 = 3+1) := ⟨by simp⟩

/-- Normalize the given outward field on its zero-free punctured domain and
apply Stokes. The Euler integral on that domain plus the original outward
normal boundary term is the sum of the actual field's angular integrals on
the positively oriented inner coordinate spheres. -/
theorem integral_euler_punctured_add_normal_eq_sum_field_spheres
    (C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (c : A → Topology.BallChart 4 (𝓡 4) M)
    (hdisj : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : Euclidean4) 2)
      ((c b).chart '' closedBall (0 : Euclidean4) 2))
    (hinside : ∀ a, (c a).chart '' closedBall (0 : Euclidean4) 1 ⊆ interior K)
    (hpos : ∀ (a : A) (z : sphere (0 : Euclidean4) 1),
      Orientation.map (Fin 4)
        (((c a).chart.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
          ((c a).sphere_subset_source z.property)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation = o.orientation ((c a).chart z.val))
    (σ : SmoothRiemannianMetric (𝓡 3) (sphere (0 : Euclidean4) 1)) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let P := K \ ⋃ a, (c a).chart '' ball (0 : Euclidean4) 1
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    let _ : CompactSpace P := isCompact_iff_compactSpace.mp
      (Topology.SmoothBoundaryAtlas.isCompact_punctureBalls hK c)
    ∀ (V : (x : K) → TangentSpace (𝓡∂ 4) x)
      (hV : ContMDiff (𝓡∂ 4) (𝓡∂ 4).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ 4) K)))
      (_ : ∀ x, (𝓡∂ 4).IsBoundaryPoint x →
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) (V x) < 0)
      (hne : ∀ x : P, V ⟨x.val,x.property.1⟩ ≠ 0),
    let u := C.normalizedSubdomainField D sdiff_subset g V hV hne
    let β := DifferentialForm.pullback (u ∘ boundaryInclusion (𝓡∂ 4) P)
      (u.contMDiff.comp boundaryInclusion_contMDiff) (four g o)
    integralTopFormOn g o (EulerForm.four g o) P +
      integralTopForm (inducedMetric (C.inducedMetric g))
        (boundaryOrientation (C.inducedMetric g) (C.orientation o))
        (DifferentialForm.pullback (C.outwardUnitNormalMap g)
          (C.outwardUnitNormalMap g).contMDiff (four g o)) =
      ∑ a, integralTopForm σ (sphereOrientation 3 (by decide))
        (DifferentialForm.pullback (C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a)
          (C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a).contMDiff
          (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let P := K \ ⋃ a, (c a).chart '' ball (0 : Euclidean4) 1
  let D := C.punctureBalls c hdisj hinside
  let hP := Topology.SmoothBoundaryAtlas.isCompact_punctureBalls hK c
  let _ := D.toChartedSpace
  let _ := D.isManifold
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp hP
  dsimp only
  intro V hV hout hne
  let u := C.normalizedSubdomainField D sdiff_subset g V hV hne
  let β := DifferentialForm.pullback (u ∘ boundaryInclusion (𝓡∂ 4) P)
    (u.contMDiff.comp boundaryInclusion_contMDiff) (four g o)
  have hu : projection g ∘ u = (Subtype.val : P → M) := rfl
  have hStokes := integral_euler_add_boundary_section_eq_zero D hP g o u hu
  have hSigned := C.integralTopForm_punctured_boundary_eq_outer_sub_sum
    (by decide) hK c hdisj hinside g o hpos σ β
  have hOuter := (C.integralTopForm_punctured_outer_boundary hK c hdisj hinside g o β).symm.trans
    (integral_four_punctured_field_outer_eq_normal C hK g o c hdisj hinside V hV hout hne)
  rw [hOuter] at hSigned
  rw [hSigned] at hStokes
  linarith only [hStokes]

end IndexTheory.AngularForm

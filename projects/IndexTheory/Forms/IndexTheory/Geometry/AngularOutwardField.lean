import IndexTheory.Geometry.AngularBoundaryNormal
import IndexTheory.Geometry.SmoothDomainFieldLift

/-! # The outward-field boundary term in compact Chern--Gauss--Bonnet -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace IndexTheory.AngularForm
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {K : Set M}

/-- A smooth domain field with negative outward-coordinate sign has the actual
normal boundary term. The field may have zeros anywhere in the interior. -/
theorem integral_four_outwardField_eq_normal
    (C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∀ (V : (x : K) → TangentSpace (𝓡∂ 4) x)
      (hV : ContMDiff (𝓡∂ 4) (𝓡∂ 4).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ 4) K)))
      (hout : ∀ x, (𝓡∂ 4).IsBoundaryPoint x →
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) (V x) < 0),
    integralTopForm (inducedMetric (C.inducedMetric g))
      (boundaryOrientation (C.inducedMetric g) (C.orientation o))
      (DifferentialForm.pullback (C.normalizedBoundaryField g V hV hout)
        (C.normalizedBoundaryField g V hV hout).contMDiff (four g o)) =
    integralTopForm (inducedMetric (C.inducedMetric g))
      (boundaryOrientation (C.inducedMetric g) (C.orientation o))
      (DifferentialForm.pullback (C.outwardUnitNormalMap g)
        (C.outwardUnitNormalMap g).contMDiff (four g o)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  dsimp only
  intro V hV hout
  let B := BoundaryManifold (𝓡∂ 4) K
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) B :=
    inferInstanceAs (ChartedSpace (HasSmoothBoundary.boundaryModelH (𝓡∂ 4)) B)
  let _ : IsManifold (𝓡 3) ∞ B :=
    inferInstanceAs (IsManifold (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) ∞ B)
  let W : (p : B) → TangentSpace (𝓡 4) p.val.val := fun p =>
    mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : K → M) p.val (V p.val)
  have hW : ContMDiff (𝓡 3) (𝓡 4).tangent ∞
      (fun p => (⟨p.val.val,W p⟩ : TangentBundle (𝓡 4) M)) :=
    (C.contMDiff_subtype_val.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (hV.comp boundaryInclusion_contMDiff)
  exact integral_four_boundaryField_eq_outwardNormal C hK g o W hW
    (fun p => C.inner_inclusion_outwardNormal_pos_of_head_neg g p (V p.val)
      (hout p.val p.property))

end IndexTheory.AngularForm

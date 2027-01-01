import IndexTheory.Geometry.SmoothSubdomainFieldLift
import IndexTheory.Topology.PuncturedInnerBoundary

/-! # The same normalized field on actual inner coordinate spheres -/

noncomputable section
open Bundle Manifold Set Metric
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} {A M : Type*} [Finite A] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] {K : Set M}
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- On an actual inner sphere, normalization of the original domain field
agrees with normalization of any ambient field that agrees with its inclusion
differential there. Nonvanishing of the ambient field on that sphere is
proved from the original field; it is not an additional premise. -/
theorem normalizedSubdomainField_inner_eq_ambient
    (C : SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K) (hK : IsClosed K)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M)
    (c : A → BallChart (n+1) (𝓡 (n+1)) M)
    (hdisj : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2)
      ((c b).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2))
    (hinside : ∀ a, (c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1
      ⊆ interior K) (a : A) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let P := K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    let F := C.puncturedInnerBoundaryDiffeomorph hK c hdisj hinside a
    let S := sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1
    let s : C^∞⟮𝓡 n, S; 𝓡∂ (n+1), P⟯ :=
      ⟨fun z => (F z).val.val,
        boundaryInclusion_contMDiff.comp (_root_.contMDiff_subtype_val.comp F.contMDiff)⟩
    let q : C^∞⟮𝓡 n, S; 𝓡 (n+1), M⟯ :=
      ⟨fun z => (s z).val,D.contMDiff_subtype_val.comp s.contMDiff⟩
    let j : S → K := fun z => ⟨(s z).val,(s z).property.1⟩
    ∀ (V : (x : K) → TangentSpace (𝓡∂ (n+1)) x)
      (hV : ContMDiff (𝓡∂ (n+1)) (𝓡∂ (n+1)).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ (n+1)) K)))
      (hne : ∀ x : P, V ⟨x.val,x.property.1⟩ ≠ 0)
      (Z : (x : M) → TangentSpace (𝓡 (n+1)) x)
      (hZ : ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
        (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 (n+1)) M)))
      (_ : ∀ z, mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) (j z)
        (V (j z)) = Z (q z)),
      ∃ hZne : ∀ z, Z (q z) ≠ 0,
        (C.normalizedSubdomainField D sdiff_subset g V hV hne).comp s =
          normalizeAlong g q (fun z => Z (q z)) (hZ.comp q.contMDiff) hZne := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let P := K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  let _ := D.isManifold
  let F := C.puncturedInnerBoundaryDiffeomorph hK c hdisj hinside a
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1
  let s : C^∞⟮𝓡 n, S; 𝓡∂ (n+1), P⟯ :=
    ⟨fun z => (F z).val.val,
      boundaryInclusion_contMDiff.comp (_root_.contMDiff_subtype_val.comp F.contMDiff)⟩
  let q : C^∞⟮𝓡 n, S; 𝓡 (n+1), M⟯ :=
    ⟨fun z => (s z).val,D.contMDiff_subtype_val.comp s.contMDiff⟩
  let j : S → K := fun z => ⟨(s z).val,(s z).property.1⟩
  dsimp only
  intro V hV hne Z hZ hagree
  have hZne : ∀ z : S, Z (q z) ≠ 0 := by
    intro z hz
    apply hne (s z)
    apply (C.mfderiv_subtypeVal_bijective (j z)).injective
    simpa only [map_zero] using (hagree z).trans hz
  refine ⟨hZne,?_⟩
  apply ContMDiffMap.ext
  intro z
  apply Subtype.ext
  change (⟨(s z).val,
    (Real.sqrt (g.inner (q z)
      (mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) (j z) (V (j z)))
      (mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) (j z) (V (j z)))))⁻¹ •
        (mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) (j z) (V (j z)))⟩ :
      TangentBundle (𝓡 (n+1)) M) =
    ⟨q z,(Real.sqrt (g.inner (q z) (Z (q z)) (Z (q z))))⁻¹ • Z (q z)⟩
  rw [hagree z]
  rfl

end DifferentialGeometry.Topology.SmoothBoundaryAtlas

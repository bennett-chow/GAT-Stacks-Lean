import IndexTheory.Geometry.AngularFieldHomotopy
import IndexTheory.Geometry.SmoothDomainNormalLift

/-! # Outward boundary fields give the actual normal angular integral -/
noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace IndexTheory.AngularForm
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {K : Set M}
local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (Euclidean4 × Euclidean4) - finrank ℝ ℝ) → ℝ)

/-- Every smooth strictly outward field on the boundary has the same normalized
angular integral as the actual outward unit normal. The metric and the
outward-first boundary orientation are those induced by the given domain. -/
theorem integral_four_boundaryField_eq_outwardNormal
    (C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let B := BoundaryManifold (𝓡∂ 4) K
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) B :=
      inferInstanceAs (ChartedSpace (HasSmoothBoundary.boundaryModelH (𝓡∂ 4)) B)
    let _ : IsManifold (𝓡 3) ∞ B :=
      inferInstanceAs (IsManifold (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) ∞ B)
    let q : C^∞⟮𝓡 3, B; 𝓡 4, M⟯ :=
      ⟨fun x => x.val.val,C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff⟩
    ∀ (V : (p : B) → TangentSpace (𝓡 4) p.val.val)
      (hV : ContMDiff (𝓡 3) (𝓡 4).tangent ∞
        (fun p => (⟨p.val.val,V p⟩ : TangentBundle (𝓡 4) M)))
      (hout : ∀ p, 0 < g.inner p.val.val (V p) (vec (C.outwardUnitNormalMap g p))),
    let u := normalizeAlong g q V hV (fun p hv => (ne_of_gt (hout p)) (by rw [hv,map_zero]; rfl))
    integralTopForm (inducedMetric (C.inducedMetric g))
      (boundaryOrientation (C.inducedMetric g) (C.orientation o))
      (DifferentialForm.pullback u u.contMDiff (four g o)) =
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
  let q : C^∞⟮𝓡 3, B; 𝓡 4, M⟯ :=
    ⟨fun x => x.val.val,C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff⟩
  let ν := C.outwardUnitNormalMap g
  let N : (p : B) → TangentSpace (𝓡 4) (q p) := fun p => vec (ν p)
  have hN : ContMDiff (𝓡 3) (𝓡 4).tangent ∞
      (fun p => (⟨q p,N p⟩ : TangentBundle (𝓡 4) M)) :=
    (MetricUnitTangent.contMDiff_iff g ν).mp ν.contMDiff
  have hpair : ∀ p, 0 < g.inner (q p) (V p) (N p) := hout
  have hν : normalizeAlong g q N hN
      (fun p hv => by simpa [hv] using hpair p) = ν := by
    apply ContMDiffMap.ext
    intro p
    apply Subtype.ext
    change (⟨q p,(Real.sqrt (g.inner (q p) (N p) (N p)))⁻¹ • N p⟩ :
      TangentBundle (𝓡 4) M) = (ν p).val
    have hunit : g.inner (q p) (N p) (N p) = 1 := (ν p).property
    rw [hunit,Real.sqrt_one,inv_one,one_smul]
    rfl
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp
    (((𝓡∂ 4).isClosed_boundary (M := K) (n := ∞) (by simp)).isCompact)
  have hi := integral_four_normalizeAlong_eq_of_inner_pos g o q V N hV hN hpair
    (inducedMetric (C.inducedMetric g))
    (boundaryOrientation (C.inducedMetric g) (C.orientation o))
  dsimp only at hi
  simpa only [hν] using hi

end IndexTheory.AngularForm

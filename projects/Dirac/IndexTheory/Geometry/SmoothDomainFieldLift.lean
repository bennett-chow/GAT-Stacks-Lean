import IndexTheory.Geometry.UnitTangentNormalization
import IndexTheory.Geometry.SmoothDomainOutwardPairing

/-! # The normalized boundary restriction of an outward domain field -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n : ℕ} {K : Set M}
local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

/-- Restrict an outward smooth domain field to the boundary, push it through
the actual inclusion differential, and normalize in the ambient metric.
Zeros in the interior are allowed. -/
def normalizedBoundaryField (C : SmoothBoundaryAtlas I (n+1) K)
    (g : SmoothRiemannianMetric I M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (V : (x : K) → TangentSpace (𝓡∂ (n+1)) x)
      (_ : ContMDiff (𝓡∂ (n+1)) (𝓡∂ (n+1)).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ (n+1)) K)))
      (_ : ∀ x, (𝓡∂ (n+1)).IsBoundaryPoint x →
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n+1))) (V x) < 0),
    C^∞⟮HasSmoothBoundary.boundaryModel (𝓡∂ (n+1)),
      BoundaryManifold (𝓡∂ (n+1)) K; SModel, MetricUnitTangent g⟯ := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro V hV hout
  let B := BoundaryManifold (𝓡∂ (n+1)) K
  let q : C^∞⟮HasSmoothBoundary.boundaryModel (𝓡∂ (n+1)), B; I, M⟯ :=
    ⟨fun p => p.val.val,C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff⟩
  let W : (p : B) → TangentSpace I (q p) := fun p =>
    mfderiv (𝓡∂ (n+1)) I (Subtype.val : K → M) p.val (V p.val)
  have hW : ContMDiff (HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))) I.tangent ∞
      (fun p => (⟨q p,W p⟩ : TangentBundle I M)) :=
    (C.contMDiff_subtype_val.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (hV.comp boundaryInclusion_contMDiff)
  exact MetricUnitTangent.normalizeAlong g q W hW (fun p hv =>
    (ne_of_gt (C.inner_inclusion_outwardNormal_pos_of_head_neg g p (V p.val)
      (hout p.val p.property))) (by change g.inner p.val.val (W p) _ = 0; rw [hv,map_zero]; rfl))

@[simp]
theorem base_normalizedBoundaryField (C : SmoothBoundaryAtlas I (n+1) K)
    (g : SmoothRiemannianMetric I M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (V : (x : K) → TangentSpace (𝓡∂ (n+1)) x)
      (hV : ContMDiff (𝓡∂ (n+1)) (𝓡∂ (n+1)).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ (n+1)) K)))
      (hout : ∀ x, (𝓡∂ (n+1)).IsBoundaryPoint x →
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n+1))) (V x) < 0)
      (p : BoundaryManifold (𝓡∂ (n+1)) K),
      MetricUnitTangent.base (C.normalizedBoundaryField g V hV hout p) = p.val.val := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro V hV hout p
  rfl

/-- The lift remembers the actual domain vector, its inclusion derivative,
and its metric norm. -/
theorem vec_normalizedBoundaryField (C : SmoothBoundaryAtlas I (n+1) K)
    (g : SmoothRiemannianMetric I M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (V : (x : K) → TangentSpace (𝓡∂ (n+1)) x)
      (hV : ContMDiff (𝓡∂ (n+1)) (𝓡∂ (n+1)).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ (n+1)) K)))
      (hout : ∀ x, (𝓡∂ (n+1)).IsBoundaryPoint x →
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n+1))) (V x) < 0)
      (p : BoundaryManifold (𝓡∂ (n+1)) K),
      let w := mfderiv (𝓡∂ (n+1)) I (Subtype.val : K → M) p.val (V p.val)
      MetricUnitTangent.vec (C.normalizedBoundaryField g V hV hout p) =
        (Real.sqrt (g.inner p.val.val w w))⁻¹ • w := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro V hV hout p
  rfl

end DifferentialGeometry.Topology.SmoothBoundaryAtlas

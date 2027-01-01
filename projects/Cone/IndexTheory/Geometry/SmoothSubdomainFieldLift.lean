import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Maps
import IndexTheory.Geometry.UnitTangentNormalization
import IndexTheory.Integration.SmoothDomainMetric

/-! # The actual unit tangent lift of a field on a smaller smooth domain -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n m : ℕ} [NeZero n] [NeZero m] {K L : Set M}
local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

/-- Restrict a smooth field to an actual smooth subdomain on which it is
nonzero, then push it through the domain inclusion and normalize. The field
may have zeros elsewhere in the larger domain. -/
def normalizedSubdomainField (C : SmoothBoundaryAtlas I n K)
    (D : SmoothBoundaryAtlas I m L) (hLK : L ⊆ K)
    (g : SmoothRiemannianMetric I M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := D.toChartedSpace
    let _ := D.isManifold
    ∀ (V : (x : K) → TangentSpace (𝓡∂ n) x)
      (_ : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ n) K)))
      (_ : ∀ x : L, V ⟨x.val,hLK x.property⟩ ≠ 0),
    C^∞⟮𝓡∂ m, L; SModel, MetricUnitTangent g⟯ := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ := D.toChartedSpace
  let _ := D.isManifold
  dsimp only
  intro V hV hne
  let q : C^∞⟮𝓡∂ m, L; 𝓡∂ n, K⟯ :=
    ⟨fun x => ⟨x.val,hLK x.property⟩,
      (C.contMDiff_iff_subtype_val _).mpr D.contMDiff_subtype_val⟩
  let r : C^∞⟮𝓡∂ m, L; I, M⟯ := ⟨Subtype.val,D.contMDiff_subtype_val⟩
  let W : (x : L) → TangentSpace I (r x) := fun x =>
    mfderiv (𝓡∂ n) I (Subtype.val : K → M) (q x) (V (q x))
  have hW : ContMDiff (𝓡∂ m) I.tangent ∞
      (fun x => (⟨r x,W x⟩ : TangentBundle I M)) :=
    (C.contMDiff_subtype_val.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (hV.comp q.contMDiff)
  refine MetricUnitTangent.normalizeAlong g r W hW ?_
  intro x hx
  apply hne x
  apply (C.mfderiv_subtypeVal_bijective (q x)).injective
  change mfderiv (𝓡∂ n) I (Subtype.val : K → M) (q x) (V (q x)) = _
  change mfderiv (𝓡∂ n) I (Subtype.val : K → M) (q x) (V (q x)) = 0 at hx
  rw [hx,map_zero]

@[simp]
theorem base_normalizedSubdomainField (C : SmoothBoundaryAtlas I n K)
    (D : SmoothBoundaryAtlas I m L) (hLK : L ⊆ K)
    (g : SmoothRiemannianMetric I M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := D.toChartedSpace
    let _ := D.isManifold
    ∀ (V : (x : K) → TangentSpace (𝓡∂ n) x)
      (hV : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ n) K)))
      (hne : ∀ x : L, V ⟨x.val,hLK x.property⟩ ≠ 0) (x : L),
      MetricUnitTangent.base (C.normalizedSubdomainField D hLK g V hV hne x) = x.val := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ := D.toChartedSpace
  let _ := D.isManifold
  dsimp only
  intro V hV hne x
  rfl

/-- The lift uses the same vector and the same ambient metric as the original
domain inclusion; there is no independently chosen unit field. -/
theorem vec_normalizedSubdomainField (C : SmoothBoundaryAtlas I n K)
    (D : SmoothBoundaryAtlas I m L) (hLK : L ⊆ K)
    (g : SmoothRiemannianMetric I M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := D.toChartedSpace
    let _ := D.isManifold
    ∀ (V : (x : K) → TangentSpace (𝓡∂ n) x)
      (hV : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ n) K)))
      (hne : ∀ x : L, V ⟨x.val,hLK x.property⟩ ≠ 0) (x : L),
      let q : K := ⟨x.val,hLK x.property⟩
      let w := mfderiv (𝓡∂ n) I (Subtype.val : K → M) q (V q)
      MetricUnitTangent.vec (C.normalizedSubdomainField D hLK g V hV hne x) =
        (Real.sqrt (g.inner x.val w w))⁻¹ • w := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ := D.toChartedSpace
  let _ := D.isManifold
  dsimp only
  intro V hV hne x
  rfl

end DifferentialGeometry.Topology.SmoothBoundaryAtlas

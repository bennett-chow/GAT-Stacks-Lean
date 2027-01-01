import Smoothability.Topology.SmoothTangentMicrobundle
import Smoothability.Topology.MicrobundleStabilization
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-! Whole-fiber linear coordinates for the original diagonal of a smooth manifold. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The actual diagonal chart obtained by carrying a preferred linear tangent trivialization
to the diagonal neighborhood. Its model target contains each entire model fiber. -/
def diagonalTangentChart (p : M) :
    TopologicalMicrobundleChart E (topologicalDiagonalSection (M := M))
      topologicalDiagonalProjection :=
  let c := vectorBundleMicrobundleChartAt E (TangentSpace I) p
  c.transportOfSourceSubset (tangentDiagonalNeighborhoodEquiv I M) (by
    intro z _
    change z ∈ (Set.univ : Set (TangentBundle I M))
    trivial)

@[simp] theorem diagonalTangentChart_baseSet (p : M) :
    ((diagonalTangentChart I p).baseSet : Set M) =
      (trivializationAt E (TangentSpace I) p).baseSet := rfl

/-- A coordinate point over an overlap belongs to the second chart's genuine source,
regardless of the size of its model vector. -/
theorem diagonalTangentChart_symm_mem_source (p q x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet ∩
      (trivializationAt E (TangentSpace I) q).baseSet) (v : E) :
    (diagonalTangentChart I p).chart.symm (x, v) ∈ (diagonalTangentChart I q).chart.source := by
  let d := tangentDiagonalNeighborhoodEquiv I M
  let e := trivializationAt E (TangentSpace I) p
  let f := trivializationAt E (TangentSpace I) q
  let w := e.toOpenPartialHomeomorph.symm (x, v)
  have hd : w ∈ d.chart.source := by
    change w ∈ (Set.univ : Set (TangentBundle I M))
    trivial
  change d.chart w ∈ d.chart.target ∩ d.chart.symm ⁻¹' f.source
  refine ⟨d.chart.map_source hd, ?_⟩
  change d.chart.symm (d.chart w) ∈ f.source
  rw [d.chart.left_inv hd]
  change e.toOpenPartialHomeomorph.symm (x, v) ∈ f.source
  rw [← e.mk_symm hx.1]
  exact f.mem_source.mpr hx.2

/-- The coordinate change of these actual diagonal charts equals the original tangent-bundle
linear equivalence at every vector on the overlap. -/
theorem diagonalTangentChart_transition (p q x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet ∩
      (trivializationAt E (TangentSpace I) q).baseSet) (v : E) :
    (diagonalTangentChart I q).chart ((diagonalTangentChart I p).chart.symm (x, v)) =
      (x, (trivializationAt E (TangentSpace I) p).coordChangeL ℝ
        (trivializationAt E (TangentSpace I) q) x v) := by
  let d := tangentDiagonalNeighborhoodEquiv I M
  let e := trivializationAt E (TangentSpace I) p
  let f := trivializationAt E (TangentSpace I) q
  let w := e.toOpenPartialHomeomorph.symm (x, v)
  have hd : w ∈ d.chart.source := by
    change w ∈ (Set.univ : Set (TangentBundle I M))
    trivial
  change f (d.chart.symm (d.chart w)) = _
  rw [d.chart.left_inv hd]
  exact e.apply_symm_apply_eq_coordChangeL f hx v

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The stabilized transition is the block linear equivalence consisting of the tangent
transition and the identity on the stabilizing coordinates. -/
def stableDiagonalLinearChange (p q x : M) : (E × V) ≃L[ℝ] (E × V) :=
  ((trivializationAt E (TangentSpace I) p).coordChangeL ℝ
    (trivializationAt E (TangentSpace I) q) x).prodCongr (ContinuousLinearEquiv.refl ℝ V)

/-- On any overlap, the totalized stabilized coordinate formula represents an actual
chart transition on the entire product fiber. It preserves the stabilizing component. -/
theorem stabilized_diagonalTangentChart_transition (p q x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet ∩
      (trivializationAt E (TangentSpace I) q).baseSet) (v : E × V) :
    let c := (diagonalTangentChart I p).stabilize V
    let d := (diagonalTangentChart I q).stabilize V
    c.chart.symm (x, v) ∈ d.chart.source ∧
    d.chart (c.chart.symm (x, v)) = (x, stableDiagonalLinearChange I V p q x v) := by
  dsimp only
  constructor
  · rw [TopologicalMicrobundleChart.stabilize_source,
      TopologicalMicrobundleChart.stabilize_symm_apply]
    exact ⟨diagonalTangentChart_symm_mem_source I p q x hx v.1, trivial⟩
  · rw [TopologicalMicrobundleChart.stabilize_symm_apply,
      TopologicalMicrobundleChart.stabilize_apply]
    dsimp only
    rw [diagonalTangentChart_transition I p q x hx]
    rfl

end Smoothability

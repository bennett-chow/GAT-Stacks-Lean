import IndexTheory.Index.TransportedH4Piece
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.CovectorSmoothTransition4
open Bundle Set Manifold
open MetricComplexCotangent TransportedH4Piece HermitianSectionChartL2 HermitianSectionL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)

/-- The actual source-to-target coframe transition preserves the FULL complex
column. No real-part projection is involved. -/
theorem frameValue_transition (source target x : M) (v : Q.complexCore.Fiber x) :
    frameValue Q target x v =
      Q.complexCore.coordChange (Q.indexAt source) (Q.indexAt target) x
        (frameValue Q source x v) := by
  change complexify (Q.realTransition (Q.indexAt x) (Q.indexAt target) x) v =
    complexify (Q.realTransition (Q.indexAt source) (Q.indexAt target) x)
      (complexify (Q.realTransition (Q.indexAt x) (Q.indexAt source) x) v)
  rw [← Q.realTransition_comp (Q.indexAt x) (Q.indexAt source) (Q.indexAt target) x,
    complexify_comp]
  rfl

/-- On the genuine base and coframe overlap, the target cutoff occurs once.
The reciprocal removes the nonzero source cutoff before the actual complex
source-to-target frame map is applied. -/
theorem chart_transition_at (targetBase targetFrame sourceBase sourceFrame x : M)
    (η θ : M → ℝ) (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber)
    (hxt : x ∈ (chartAt H targetBase).source)
    (hxs : x ∈ (chartAt H sourceBase).source)
    (hxqt : x ∈ Q.baseSet (Q.indexAt targetFrame))
    (hxqs : x ∈ Q.baseSet (Q.indexAt sourceFrame)) (hθ : θ x ≠ 0) :
    chartCoordinatesLinear I targetBase targetFrame η s
        (toEuclidean (extChartAt I targetBase x)) =
      η x • Q.complexCore.coordChange (Q.indexAt sourceFrame) (Q.indexAt targetFrame) x
        ((θ x)⁻¹ • chartCoordinatesLinear I sourceBase sourceFrame θ s
          (toEuclidean (extChartAt I sourceBase x))) := by
  rw [chart_at_image Q targetBase targetFrame x η s hxt hxqt,
    chart_at_image Q sourceBase sourceFrame x θ s hxs hxqs,
    smul_smul, inv_mul_cancel₀ hθ, one_smul,
    frameValue_transition Q sourceFrame targetFrame x]

/-- The actual Euclidean base transition runs from TARGET coordinates to
SOURCE coordinates, while the coframe transition runs from SOURCE to TARGET. -/
theorem chart_transition_at_image (targetBase targetFrame sourceBase sourceFrame x : M)
    (η θ : M → ℝ) (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber)
    (hxt : x ∈ (chartAt H targetBase).source)
    (hxs : x ∈ (chartAt H sourceBase).source)
    (hxqt : x ∈ Q.baseSet (Q.indexAt targetFrame))
    (hxqs : x ∈ Q.baseSet (Q.indexAt sourceFrame)) (hθ : θ x ≠ 0) :
    chartCoordinatesLinear I targetBase targetFrame η s
        (toEuclidean (extChartAt I targetBase x)) =
      η x • Q.complexCore.coordChange (Q.indexAt sourceFrame) (Q.indexAt targetFrame) x
        ((θ x)⁻¹ • chartCoordinatesLinear I sourceBase sourceFrame θ s
          (chartTransitionEuclid (I := I) targetBase sourceBase
            (toEuclidean (extChartAt I targetBase x)))) := by
  rw [chartTransitionEuclid_eq_chartα_image targetBase sourceBase hxt]
  exact chart_transition_at Q targetBase targetFrame sourceBase sourceFrame x η θ s
    hxt hxs hxqt hxqs hθ

end IndexTheory.Index.CovectorSmoothTransition4

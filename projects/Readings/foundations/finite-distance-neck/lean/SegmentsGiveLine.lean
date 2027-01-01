import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Line

/-! The fixed-window step for centered minimizing segments, following the pinned geometry library at bafefb7ce5ce7e40417641d67e6e95727b7bba1f. -/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.Book

open Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
  {subseq : ℕ → ℕ} {Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq}

attribute [local instance] pointedOppositeLimitTopology pointedOppositeLimitCharted
  pointedOppositeLimitSmooth pointedOppositeTermTopology pointedOppositeTermCharted
  pointedOppositeTermSmooth

theorem book_line_of_growing_segments
    (C : MetricConvergenceData Φ)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : MetricComplete L) (hconnected : ConnectedSpace L.M)
    (γ : ∀ k : ℕ, ℝ → (X.obj (subseq k)).M)
    (hcenter : ∀ k, γ k 0 = (X.obj (subseq k)).basepoint)
    (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (hsegment : ∀ k, ∀ s ∈ Set.Icc (-r k) (r k), ∀ t ∈ Set.Icc (-r k) (r k),
      riemannianEDistOf (X.obj (subseq k)).metric (γ k s) (γ k t) = ENNReal.ofReal |s - t|) :
    let P := properMetricOn L hcomplete hconnected
    let _ : MetricSpace L.M := P.ms.replaceTopology (ProperMetricOn.top_eq L P).symm
    ∃ gamma : ℝ → L.M, Isometry gamma ∧ gamma 0 = L.basepoint ∧
      ∀ s t : ℝ, riemannianEDistOf L.metric (gamma s) (gamma t) =
        ENNReal.ofReal |s - t| := by
  exact exists_pointed_line_of_growing_minimizing_segments C hreference hcomplete hconnected
    γ hcenter r hr hsegment

#print axioms book_line_of_growing_segments

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.Book
end

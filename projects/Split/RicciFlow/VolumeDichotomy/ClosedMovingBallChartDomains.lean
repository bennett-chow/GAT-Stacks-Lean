/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalInnerGeometry
import RicciFlow.VolumeDichotomy.BackwardMovingBallSourceWindow

/-! # The open region of simultaneous source agreement along one classical tail -/

noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
  (W : CandidateCanonicalLimitWitness (N := N) g f hn o)

/-- Metric at old time s in the rescaled closed flow used by the j-th chart of tail n. -/
def closedComparisonMetric (n j : ℕ) (s : ℝ) : SmoothRiemannianMetric 𝓘(ℝ, E) N :=
  let i := (W.tail n).offset + j
  scaleMetric (W.source.scale i) (W.source.scale_pos i)
    (W.source.flow.family.metric (W.source.time i + s / W.source.scale i))

/-- Largest open region on which this chart agrees with the actual source at every time. -/
def closedChartAgreement (n j : ℕ) : Opens M :=
  let Φ := W.commonMaps ((W.tail n).offset + j)
  ⟨interior {x | x ∈ Φ.source ∧ ∀ s (v w : TangentSpace 𝓘(ℝ, E) x),
    (W.metricExtension n j s).inner x v w = (W.closedComparisonMetric n j s).inner (Φ x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ : M → N) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ : M → N) x w)},
    isOpen_interior⟩

theorem closedChartAgreement_subset (n j : ℕ) :
    (W.closedChartAgreement n j : Set M) ⊆ (W.commonMaps ((W.tail n).offset + j)).source :=
  fun _ hx => (interior_subset hx).1

theorem closedChartAgreement_metric (n j : ℕ) {x : M} (hx : x ∈ W.closedChartAgreement n j)
    (s : ℝ) (v w : TangentSpace 𝓘(ℝ, E) x) :
    let Φ := W.commonMaps ((W.tail n).offset + j)
    (W.metricExtension n j s).inner x v w = (W.closedComparisonMetric n j s).inner (Φ x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ : M → N) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ : M → N) x w) :=
  (interior_subset hx).2 s v w

/-- Each fixed compact lies eventually in the same all-time agreement region. -/
theorem eventually_subset_closedChartAgreement (n : ℕ) {K : Set M} (hK : IsCompact K) :
    ∀ᶠ j in atTop, K ⊆ W.closedChartAgreement n j := by
  filter_upwards [W.metricExtension_agrees_closed_source n hK] with j hj
  obtain ⟨U,hU,hKU,hsource,hmetric⟩ := hj
  exact hKU.trans (hU.subset_interior_iff.mpr fun x hx => ⟨hsource hx,fun s => hmetric s x hx⟩)

end RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness

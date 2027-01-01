/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedScalarLimit
import RicciFlow.VolumeDichotomy.CMZInteriorRescaling

/-! # Presenting the selected limit by its actual all-pole closed sequence -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.CheegerGromovCompactness
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {W : CandidateCanonicalLimitWitness (N := N) g f hn o} {μ : M → ℝ → Measure M}
  {p : ℕ → M} {hp : ∀ n, 0 < metricScalarAt g (p n)}
  {h : ℝ} {hh : 0 < h} {hs : ∀ n, h ≤ metricScalarAt g (p n) / 2} {R : ℝ}
  {extra : ℕ → Set M → ℕ → Prop}

namespace SelectedScalarLimit
variable (Z : SelectedScalarLimit W μ p hp hh hs R extra)


/-- The physical closed sequence and its kernels present this very limit. -/
def presentation [CompactSpace N] [NeZero (Module.finrank ℝ E)] :
    ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh.le Z.entropyFloor Z.limit.limit :=
  Z.limit.closedNoncollapsedPresentation hh.le
    (fun n => W.scalarPhysicalMetric n (Z.row n) (hp n))
    (fun n => (scalarDiagonalTail W.source n (metricScalarAt g (p n))).scalarRecanonicalRicciFlowOn
      (n := n) (Z.row n) (hp n) (hs n) le_rfl)
    (fun n => W.scalarPhysicalMap n (Z.row n) (metricScalarAt g (p n)) (p n))
    Z.entropyFloor Z.pole_nash

/-- Reindexing the actual row entropy bounds gives the native all-pole
hypothesis of the interior rescaling comparison, with the same constant. -/
theorem presentation_all_pole [CompactSpace N] [NeZero (Module.finrank ℝ E)] :
    Z.presentation.AllPoleNashLower Z.entropyFloor := by
  exact Z.limit.seq_strict.tendsto_atTop.eventually Z.nash

/-- The restricted limit has the inherited four-dimensional concentration
constant independently of any exceptional-time regularity result. -/
theorem concentrated (hdim : Module.finrank ℝ E = 4) :
    Z.limit.strictPast.IsHConcentrated (bamlerHn 4) := by
  have hc : Z.limit.strictPast.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    Bamler.MetricFlow.IsHConcentrated.restrict Z.limit.limit.flow
      (Z.limit.bounds _ Subset.rfl).concentrated _
  exact (congrArg bamlerHn hdim) ▸ hc

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy

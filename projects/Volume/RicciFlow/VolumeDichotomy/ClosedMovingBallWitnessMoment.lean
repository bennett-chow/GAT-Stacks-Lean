/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportProducer

/-! # The original single-slice curvature moment from the closed approximating flows -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The original ball moment follows for a witnessed classical model from the
past-half compact-flow curvature integral of Bamler III, Theorem 2.28. The
dyadic Ricci constants, chart capture and potential minimum are all supplied. -/
theorem liWangBallMoment_of_bamler_past_integral
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hBamler : BamlerPastCurvatureMomentStatement E N) : LiWangBallMomentStatement g f := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; decide⟩
  let _ : Nonempty M := ⟨o⟩
  obtain ⟨p,hp⟩ := normalizedGradientRicciSoliton_exists_potential_minimizer hn
  obtain ⟨K₀,hK,hRic⟩ := W.exists_closedMomentDyadicRicciStatement p hp
  exact W.liWangBallMoment_of_closed_dyadic_ricci p hp hBamler one_pos hK hRic

end RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness

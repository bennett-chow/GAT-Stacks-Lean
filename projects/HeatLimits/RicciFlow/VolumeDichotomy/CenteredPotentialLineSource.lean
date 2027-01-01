/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredPotentialLineExtraction
import RicciFlow.VolumeDichotomy.CenteredChartRicciGradient
import RicciFlow.VolumeDichotomy.CenteredLineSectionalSign

/-! # Unconditional centered potential line extraction in dimension four -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The actual canonical centered fields construct the common potential line.
No local line, product, or derivative-limit hypothesis is assumed. -/
theorem centeredPotentialLineExtraction_of_normalizedGradientRicciSoliton
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4) :
    CenteredPotentialLineExtractionStatement hn := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro x m hm hfloor h r R hh hsmall c hf hq
  exact c.exists_centeredPotentialLine_of_ricci_gradient_tendsto hn hm hfloor hh hsmall hf hq
    (fun s hs y w => c.centered_ricci_gradient_tendsto_zero hn hm hfloor hh hsmall hf hq
      ⟨hs.1.le,hs.2.le⟩ y w)

end RicciFlow.VolumeDichotomy

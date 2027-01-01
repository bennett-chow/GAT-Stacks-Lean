/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciFlow.EntropyFour

/-!
# Scalar noncollapse for closed four-dimensional Ricci flows

The actual four-dimensional entropy bound supplies the general lower-W
noncollapse argument. This removes the dimension-three restriction on the
upstream closed-flow theorem without assuming any curvature bound on the flow.

Source: Chow et al., *The Ricci Flow: Techniques and Applications, Part IV*,
`MSM206/tex/chapters/chapter28.tex`, theorem `notes_and_commentary:lbl266`.
-/

namespace DifferentialGeometry.PDE.RicciFlow.Perelman
open Set MeasureTheory Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [CompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]

/-- Scalar-curvature no-local-collapse for an actual closed four-dimensional
Ricci flow on a finite half-open time interval, below any fixed positive scale. -/
theorem strongScalarNoLocalCollapsing_four
    {Tmax : ℝ} (hTmax : 0 < Tmax)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 Tmax hTmax))
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 4)
    {ρ : ℝ} (hρ : 0 < ρ) : StrongScalarNoLocalCollapsing S ρ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  apply strongScalarNoLocalCollapsing_of_lowerW hTmax S hS.smoothMetric hρ
  intro a ha
  obtain ⟨L, hL⟩ := Entropy.flowW_uniform_lower_four hTmax S hS hdim ρ ha
  exact ⟨L, fun t hta θ hθ hθρ v hv hp hm => hL t hta θ hθ hθρ v hv hp hm⟩
end DifferentialGeometry.PDE.RicciFlow.Perelman

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedMeasuredCylinder
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SupportedParallelTangent

/-! # The measured round representative is a tangent of the same steady pole -/
noncomputable section
open Set Bamler Bamler.MetricFlow Bamler.MetricFlowPair
universe u
namespace BryantBlueprint
variable {S : ClosedFlowSource.{u}} {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    {s : P.times} {p : P.flow.Slice s} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- The metric round seed yields a genuinely measured round tangent at the same
source pole, retaining the terminal time in the almost-everywhere isometry. -/
theorem EntropyFlatTangent.exists_measured_round_tangent (E : EntropyFlatTangent S Q)
    (hq : P.IsTangentFlowAtInfinity s p Q) (hround : HasRoundThreeCylinderSlices Q) :
    ∃ V : MetricFlowPair.{u} (Iic (0 : ℝ)),
      P.IsTangentFlowAtInfinity s p V ∧ IsRoundShrinkingCylinder V := by
  obtain ⟨F, μ, e, he, _, hv⟩ := E.exists_measured_round_representative hround
  exact ⟨_, isTangentFlowAtInfinity_of_vertex_isometry hq e he, hv⟩

end BryantBlueprint

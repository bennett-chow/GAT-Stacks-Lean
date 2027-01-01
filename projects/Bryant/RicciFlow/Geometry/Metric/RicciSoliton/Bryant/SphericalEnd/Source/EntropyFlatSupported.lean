/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.EntropyFlatRepresentative
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalLimitSupport

/-! # A supported physical tangent retaining its constant limiting entropy -/
noncomputable section
open Set Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
namespace BryantBlueprint.EntropyFlatTangent
universe u
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- The support pair entering the original-source regularity theorem can
also be realized by original Ricci flows with the same constant limiting
entropy at every depth. The proposed round tangent is retained by the
measured almost-always isometry, including its terminal point. -/
theorem exists_realized_support_limit (E : EntropyFlatTangent S Q) :
    ∃ (F : MetricFlow.{u} (Iic (0 : ℝ))) (μ : F.ConjugateHeatFlow)
      (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ)),
      0 ∈ e.times ∧ (ofConjugateHeatFlowSupport μ).HasSingletonSlice 0 ∧
      (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4) ∧
      (ofConjugateHeatFlowSupport μ).flow.IsFutureContinuous ∧
      ∃ E' : EntropyFlatTangent S (ofConjugateHeatFlowSupport μ), E'.entropy = E.entropy := by
  obtain ⟨F, μ, e, hz, _, hs, hc, hf⟩ := E.toPhysicalTangentSequence.exists_realized_support_limit
  exact ⟨F, μ, e, hz, hs, hc, hf, E.nonempty_of_tangent_isometry e hz⟩

end BryantBlueprint.EntropyFlatTangent

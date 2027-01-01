/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalCoveredRadiusAtlas
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalLimitSliceMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.EntropyFlatSupported

/-! # A full-kernel-measure Ricci-flow atlas on the supported physical tangent

The curvature radii, local charts and almost-selfsimilar estimates are all
realized on the same physical flows after the single atlas subsequence.
-/
noncomputable section
open Set Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
universe u
namespace BryantBlueprint.EntropyFlatTangent
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- An original entropy-flat physical tangent admits a supported representative,
a sequence of the original metrics, and a preterminal smooth chart union of full
kernel measure at almost every time simultaneously at all later poles. -/
theorem exists_full_kernel_measure_radiusAtlas (E : EntropyFlatTangent S Q) :
    ∃ (F : MetricFlow.{u} (Iic (0 : ℝ))) (μ : F.ConjugateHeatFlow)
      (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ)),
      0 ∈ e.times ∧ (ofConjugateHeatFlowSupport μ).flow.IsFutureContinuous ∧
      (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4) ∧
      ∃ (E' : EntropyFlatTangent S (ofConjugateHeatFlowSupport μ)),
        E'.entropy = E.entropy ∧
        ∃ (B : PhysicalSourceSlabs E'.toPhysicalTangentSequence)
          (p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩)
          (D : B.RadiusAtlas p), D.HasFullKernelMeasure := by
  obtain ⟨F, μ, e, hz, _, hc, hf, E', hE⟩ := E.exists_realized_support_limit
  obtain ⟨B⟩ := E'.toPhysicalTangentSequence.nonempty_physicalSourceSlabs
  obtain ⟨p⟩ := (ofConjugateHeatFlowSupport μ).nonempty_slice ⟨0, mem_Iic.mpr le_rfl⟩
  obtain ⟨D⟩ := B.nonempty_radiusAtlas hc hf p
  exact ⟨F, μ, e, hz, hf, hc, E', hE, B, p, D,
    PhysicalSourceSlabs.RadiusAtlas.ae_kernel_null_outside_charts B D hc
      (B.hasLocalFourthPowerMass hc)⟩

end BryantBlueprint.EntropyFlatTangent

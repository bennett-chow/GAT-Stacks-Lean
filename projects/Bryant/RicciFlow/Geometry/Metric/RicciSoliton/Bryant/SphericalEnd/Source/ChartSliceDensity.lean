/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalRadiusAtlas
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalLimitSliceMass

/-! # Density of the heat-convergent original charts in the measured tangent

The terminal pole has a singleton slice. Hence every earlier row based there
is the distinguished probability, whose support is the entire slice.
-/
noncomputable section
open Set MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- The chart union for this radius and correspondence has full kernel measure
as a consequence of the local fourth-power mass estimates of the physical flows. -/
theorem RadiusAtlas.fullKernelMeasure (D : B.RadiusAtlas p)
    (hc : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4)) :
    D.HasFullKernelMeasure :=
  RadiusAtlas.ae_kernel_null_outside_charts B D hc (B.hasLocalFourthPowerMass hc)

/-- At almost every negative time every nonempty open subset of the actual
metric slice meets the smooth approximation charts of the original flows. -/
theorem RadiusAtlas.ae_dense_slice (D : B.RadiusAtlas p)
    (hc : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4)) :
    let P := ofConjugateHeatFlowSupport μ
    ∀ᵐ t : ℝ, ∀ ht : t ∈ P.times, t < 0 →
      Dense {y | (⟨⟨t, ht⟩, y⟩ : P.flow.SpaceTime) ∈ ⋃ j, range (D.chart j).lim.toSpaceTime} := by
  let P := ofConjugateHeatFlowSupport μ
  let t₀ : P.times := ⟨0, mem_Iic.mpr le_rfl⟩
  let : Subsingleton (P.flow.Slice t₀) := R.terminal.2
  filter_upwards [D.fullKernelMeasure hc] with t h
  intro ht hneg
  let s : P.times := ⟨t, ht⟩
  let U := {y | (⟨s, y⟩ : P.flow.SpaceTime) ∈ ⋃ j, range (D.chart j).lim.toSpaceTime}
  have hts : s < t₀ := hneg
  have hnull : (P.conjugate.probability s).toMeasure Uᶜ = 0 := by
    rw [← P.conjugate.kernel_eq_probability_of_subsingleton s t₀ hts.le p]
    exact h ht hneg t₀ p hts
  have hU : U ∈ ae (P.conjugate.probability s).toMeasure := mem_ae_iff.mpr hnull
  have hs := Measure.support_subset_of_isClosed isClosed_closure
    (Filter.mem_of_superset hU (subset_closure (s := U)))
  rw [P.fullSupport s] at hs
  exact fun y => hs (mem_univ y)

end BryantBlueprint.PhysicalSourceSlabs

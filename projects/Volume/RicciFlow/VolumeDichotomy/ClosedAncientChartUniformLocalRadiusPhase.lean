/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAncientChartNormalizedPhysicalPatch
import RicciFlow.VolumeDichotomy.ClosedAncientChartNormalizedPhaseOnPatch

/-! # The original native radius has one local phase budget on every scale -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Actual normalized coordinates construct local approximations of the
prescribed original radius. The number 28 is fixed before the scale and
center; each genuine center-containing patch is fixed before tolerance. -/
theorem original_chart_uniform_local_radius_phase
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (mono : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let G := K.lim.toRegularPartChart.characteristicProductMetric 1 (by norm_num)
    let R (q : K.lim.toRegularPartChart.interiorTimeDomain × K.lim.Carrier) :=
      P.originalAncientChartRadius σ K q.1 q.2
    ∀ r ∈ Ioo (0 : ℝ) 1, ∀ p : K.lim.toRegularPartChart.interiorTimeDomain × K.lim.Carrier,
      ∃ B : Set (K.lim.toRegularPartChart.interiorTimeDomain × K.lim.Carrier), IsOpen B ∧ p ∈ B ∧
        ∀ δ : ℝ, 0 < δ → ∃ u : (K.lim.toRegularPartChart.interiorTimeDomain × K.lim.Carrier) → ℝ,
          ContMDiffOn ((𝓘(ℝ)).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞ u B ∧
          (∀ q ∈ B, |u q - characteristicRadiusPhase r (R q)| ≤ δ) ∧
          ∀ q ∈ B, ∀ v : TangentSpace ((𝓘(ℝ)).prod (𝓡 K.lim.dim)) q,
            |mvfderiv ((𝓘(ℝ)).prod (𝓡 K.lim.dim)) u q v| ≤
              (28/r^2)*Real.sqrt (G.inner q v v) := by
  intro G R r hr p
  obtain ⟨W,U,compact,a,b,ab,band,S,ψ,B,openB,member,sourceB,imageB,same,forward,distance⟩ :=
    K.lim.toRegularPartChart.exists_normalized_characteristic_physical_patch p
  have originalBand : Icc a b ⊆ interior K.lim.times :=
    band.trans (interior_mono K.lim.openTimes_subset)
  refine ⟨B,openB,member,?_⟩
  intro δ positive
  exact P.original_chart_normalized_phase_approximation_on_patch hdim full conc σ mono K p
    W U compact ab originalBand hr.1 hr.2.le S ψ distance
    B openB sourceB imageB same forward δ positive
end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

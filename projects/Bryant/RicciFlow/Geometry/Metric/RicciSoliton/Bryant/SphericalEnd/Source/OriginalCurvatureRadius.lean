/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalRadiusData
import RicciFlow.Bamler.Structure.CanonicalOriginalContinuousRadius

/-! # A continuous curvature radius along the actual closed source sequence

The original-data curvature-radius theorem is applied to the compact Ricci
flow metrics, their physical heat kernels, the actual second poles and the
same measured correspondence. Positivity detects smooth convergence. No
density or relative compactness of that smooth locus is assumed here.
-/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped ContDiff Manifold Topology ENNReal NNReal
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)

/-- The physical sequence to a concentrated supported limit has the required
canonical radius, at every point and for every physical point approximation. -/
theorem hasOriginalRadiusSelection
    (hc : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4)) :
    B.HasOriginalRadiusSelection := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  let Pinf := ofConjugateHeatFlowSupport μ
  have hT : IsGreatest Pinf.times 0 := ⟨mem_Iic.mpr le_rfl, fun _ h => h⟩
  obtain ⟨p⟩ := Pinf.nonempty_slice ⟨0,hT.1⟩
  have hl (t : ℝ) (ht : t ∈ Pinf.times) : ∃ s ∈ Pinf.times, s < t := by
    have h : t ≤ 0 := ht
    exact ⟨t-1, show t-1 ≤ 0 by linarith, by linarith⟩
  have hh := exists_canonical_original_continuous_radius (M := fun _ => S.Space)
    F μ ordConnected_Iic hl hc B.originalSolution (fun _ => ordConnected_Ioc)
    interior_subset_regular exists_earlier_source_time B.ricci B.rescaled hT greatest
    (τ₀ := 1) zero_lt_one R.terminal eventually_unit_time eventually_subset_physicalWindow p
    (fun k => (S.coords (R.physicalPoleTime (B.index k))).symm (R.physicalPole (B.index k)))
    B.eventually_unit_entropy B.originalCorrespondenceOnSupports
    B.originalCorrespondenceOnSupports_tendsto
  obtain ⟨ρ, hρ, C, he, ht, hconv, hI, hIn, hcompat, r, hcont, hz, hp, _, hall⟩ := hh
  exact ⟨ρ,hρ,C,he,ht,hconv,hI,hIn,hcompat,r,hcont,hz,hp,hall⟩

end BryantBlueprint.PhysicalSourceSlabs

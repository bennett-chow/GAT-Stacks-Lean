/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalRadiusAtlas
import RicciFlow.Bamler.Structure.CanonicalOriginalRadiusCoveredAtlas

/-! # The canonical radius atlas for the physical tangent sequence

This specializes the splitting-codimension-one result at dimension four.
The radius and chart family are selected on one original subsequence.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Structure
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)

/-- Every original physical realization of the supported future-continuous
tangent has a heat-convergent positive-radius atlas with parabolic sublevel covers. -/
theorem nonempty_radiusAtlas
    (hc : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4))
    (hf : (ofConjugateHeatFlowSupport μ).flow.IsFutureContinuous)
    (p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩) :
    Nonempty (B.RadiusAtlas p) := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  let Pinf := ofConjugateHeatFlowSupport μ
  have hT : IsGreatest Pinf.times 0 := ⟨mem_Iic.mpr le_rfl, fun _ h => h⟩
  have hl (t : ℝ) (ht : t ∈ Pinf.times) : ∃ s ∈ Pinf.times, s < t := by
    have h : t ≤ 0 := ht
    exact ⟨t-1, show t-1 ≤ 0 by linarith, by linarith⟩
  have hnative : CanonicalOriginalRadiusCoveredAtlas.{u, u} 4 1 :=
    (canonicalSplittingRegularity_one 4).exists_canonical_original_radius_covered_atlas
  obtain ⟨r₀, C₀, hconst, hnative'⟩ := hnative
  have h := hnative' (M := fun _ => S.Space) F μ hf ordConnected_Iic hl hc
    B.originalSolution (fun _ => ordConnected_Ioc) interior_subset_regular
    exists_earlier_source_time B.ricci B.rescaled hT greatest
    (τ₀ := 1) zero_lt_one R.terminal eventually_unit_time eventually_subset_physicalWindow p
    (fun k => (S.coords (R.physicalPoleTime (B.index k))).symm (R.physicalPole (B.index k)))
    B.eventually_unit_entropy B.originalCorrespondenceOnSupports
    B.originalCorrespondenceOnSupports_tendsto
  obtain ⟨ρ, hρ, C, _, _, hconv, hI, hIn, hcompat, rad, hcont, hz, _, hsup, hfull,
    _, _, _, _, hcov, C', hsetting, hpoint, ι, hic, chart, hopen, hUnion, _, htr, hheat, ht, _⟩ := h
  refine ⟨⟨ρ, hρ, C, hconv, hI, hIn, hcompat, rad, hcont, hz, hsup, hfull,
    ?_, C', hsetting, hpoint, ι, hic, chart, ⟨hopen, hUnion⟩, htr, hheat, ht⟩⟩
  intro m n
  let η : Ioi (0 : ℝ) := ⟨1/2, by norm_num⟩
  let params : (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ) :=
    ((B.Y, ⟨1, mem_Ioi.mpr zero_lt_one⟩), (n, m), η)
  refine ⟨r₀ params, (hconst params).1.1, C₀ params, ?_⟩
  intro r hr
  have hpast : 0 - ((m : ℝ≥0) : ℝ) - (η : ℝ) ^ 2 ∈ Pinf.times := by
    change 0 - ((m : ℝ≥0) : ℝ) - (η : ℝ) ^ 2 ≤ 0
    linarith [sq_nonneg (η : ℝ), NNReal.coe_nonneg (m : ℝ≥0)]
  exact hcov n m η hpast r hr 5 (by norm_num)
    (show 0 - ((m : ℝ≥0) : ℝ) ≤ 0 by simp)

end BryantBlueprint.PhysicalSourceSlabs

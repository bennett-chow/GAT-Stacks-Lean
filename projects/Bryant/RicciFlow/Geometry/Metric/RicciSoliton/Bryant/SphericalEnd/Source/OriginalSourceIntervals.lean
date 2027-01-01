/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CanonicalPhysicalCorrespondence

/-! # Original compact Ricci flow solutions on their rescaled time intervals -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped ContDiff Manifold Topology
namespace BryantBlueprint.PhysicalSourceSlabs
universe u
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

/-- The increasing open-left domains and their regular interiors as
Ricci-flow solution intervals. -/
abbrev originalInterval (j : ℕ) : RealTimeInterval :=
  RealTimeInterval.openClosed (-((j : ℝ) + 1)) 0 0 (greatest j).1

/-- The original solution with the physical tensor dilation on this interval. -/
def originalSolution (j : ℕ) : SolutionOn (I := 𝓘(ℝ, Euc 4)) (M := S.Space) (originalInterval j) :=
  ⟨⟨R.physicalMetricFamily (B.index j)⟩⟩

theorem interior_subset_regular (j : ℕ) :
    interior (originalInterval j).carrier ⊆ (originalInterval j).regular := by
  change interior (Ioc _ _) ⊆ Ioo _ _
  rw [interior_Ioc]

theorem exists_earlier_source_time (j : ℕ) (t : ℝ) (ht : t ∈ (originalInterval j).carrier) :
    ∃ s ∈ (originalInterval j).carrier, s < t := by
  obtain ⟨s, hs, hst⟩ := exists_between ht.1
  exact ⟨s, ⟨hs,hst.le.trans ht.2⟩, hst⟩

/-- A fixed unit-depth Nash entropy anchor in the same physical gauge,
eventually strictly inside every source domain. -/
theorem eventually_unit_entropy :
    ∀ᶠ j in atTop, -B.Y ≤ pointedNashEntropy (B.originalSolution j).base.metric
      (B.normalizedKernel j) (0 - 1) 0
      ((S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j))) := by
  apply Eventually.of_forall
  intro j
  have h : (1 : ℝ) ∈ Ioc 0 ((j : ℝ) + 1) := ⟨zero_lt_one, by linarith [Nat.cast_nonneg (α := ℝ) j]⟩
  rw [zero_sub]
  exact B.entropy j 1 h

theorem eventually_unit_time : ∀ᶠ j : ℕ in atTop, (0 : ℝ) - 1 ∈ (originalInterval j).carrier := by
  filter_upwards [eventually_ge_atTop 1] with j hj
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  exact ⟨by linarith, by norm_num⟩

end BryantBlueprint.PhysicalSourceSlabs

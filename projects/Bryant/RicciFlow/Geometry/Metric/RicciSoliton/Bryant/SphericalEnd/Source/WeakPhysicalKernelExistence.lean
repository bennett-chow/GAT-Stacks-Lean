/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.WeakPhysicalKernel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PointedScales
import RicciFlow.Geometry.Metric.Family.OpenPullback
import RicciFlow.Analysis.Heat.Evolving.KernelConstruction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Restart.SolutionBounds

/-! # Existence of the physical fundamental solution on regular closed slabs

Peng Lu's compact evolving heat-kernel construction applies to the closed
source because its Ricci-flow solution has smooth chart Gram coefficients on
the open regular interval. Compact subslabs thus carry a single canonical
kernel agreeing with all original transition rows on the slab. -/

open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Topology ContDiff Manifold ENNReal

noncomputable section
namespace BryantBlueprint
universe u
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "I₄" => 𝓘(ℝ, Euc 4)
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩

/-- Smooth coefficients on the open regular interval supply the closed
fundamental-solution hypothesis on each compact subslab of the interval. -/
theorem ClosedFlowSource.metricFamilyLocallySmoothOn (S : ClosedFlowSource.{u})
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < S.endTime) :
    MetricFamilyLocallySmoothOn S.solution.family.metric a b := by
  apply RicciFlow.Geometry.Metric.Family.metricFamilyLocallySmoothOn_of_chartGramMatrix _ hab
  intro x i j
  exact (chartGram_smooth_of_solution S.solves x i j).mono
    (Set.prod_mono_left (fun _ h => ⟨ha.trans_le h.1, h.2.trans_lt hb⟩))

/-- A positive fundamental solution exists on each regular closed slab and
represents every transition row of the given metric flow on that slab. -/
theorem ClosedFlowSource.exists_identified_physical_kernel (S : ClosedFlowSource.{u})
    (a b : Ico 0 S.endTime) (ha : 0 < (a : ℝ)) (hab : a < b) (p : S.flow.Slice b) :
    ∃ (K : KernelFunction S.Space) (hK : IsEvolvingHeatKernel S.solution.family.metric a b K),
      ∀ (s t : Ico 0 S.endTime) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : S.Space),
        transitionProbabilityIn S.coords s t hst.le x =
          conjugateKernelProbability S.solution.family.metric K hK has hst.le htb x := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace b p
  obtain ⟨K,hK,_⟩ :=
    compactEvolvingHeatKernelConclusion_of_innerProduct S.solution.family.metric
      (show (a : ℝ) < b from hab) (S.metricFamilyLocallySmoothOn ha hab.le b.property.2)
  exact ⟨K, hK, S.transitionProbabilityIn_eq_conjugateKernelProbability a b hK⟩

end BryantBlueprint

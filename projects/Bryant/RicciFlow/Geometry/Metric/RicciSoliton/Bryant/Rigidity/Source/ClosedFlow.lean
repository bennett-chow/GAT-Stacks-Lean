/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.HeatPresentation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalVossWeyl

/-! # The finite-time source in the definition of a singularity model -/

open Set Filter MeasureTheory Manifold Bamler
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
noncomputable section
namespace BryantBlueprint
universe u
local notation "I₄" => 𝓘(ℝ, Euc 4)

/-- A single closed four-manifold with a smooth Ricci flow on a finite time interval.
The metric flow uses the actual length distance and the heat equation of that solution. -/
structure ClosedFlowSource where
  Space : Type u
  [topology : TopologicalSpace Space]
  [charts : ChartedSpace (Euc 4) Space]
  [manifold : IsManifold I₄ ∞ Space]
  [hausdorff : T2Space Space]
  [compact : CompactSpace Space]
  endTime : ℝ
  positiveTime : 0 < endTime
  solution : SolutionOn (I := I₄) (M := Space)
    (RealTimeInterval.closedOpen 0 endTime positiveTime)
  solves : IsSolutionOn solution
  flow : MetricFlow.{u} (Ico 0 endTime)
  coords : SliceCoordinates Space flow
  presentation : IsGeometricPresentation coords
    (fun t => riemannianEDistOf (I := I₄) (solution.base.metric t))
    (fun φ => ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ φ)
    (fun t φ x => laplacian (LeviCivita (solution.base.metric t)) (solution.base.metric t) φ x)

/-- The blow-up scales and basepoints all belong to the same closed source flow. -/
def IsClosedFlowBlowup (Q : MetricFlowPair.{u} (Iio (0 : ℝ))) : Prop :=
  ∃ S : ClosedFlowSource.{u}, IsFiniteTimeBlowupPair S.flow Q

/-- The negative-time part of a pointed ancient flow, carrying the specified terminal
conjugate heat kernel. The closed base-time slice plays no role in compact-interval convergence. -/
def negativeTimePair (F : MetricFlow.{u} (Iic (0 : ℝ)))
    (p : F.Slice ⟨0, self_mem_Iic⟩) : MetricFlowPair.{u} (Iio (0 : ℝ)) :=
  (F.pointedPastPair ⟨0, self_mem_Iic⟩ p).restrict (by
    intro t (ht : t < 0)
    exact ⟨ht.le, ht.le⟩)

/-- Every negative time is an actual time of the pointed pair. -/
theorem negativeTimePair_fullyDefined (F : MetricFlow.{u} (Iic (0 : ℝ)))
    (p : F.Slice ⟨0, self_mem_Iic⟩) : Iio (0 : ℝ) ⊆ (negativeTimePair F p).times :=
  fun t (ht : t < 0) => ⟨ht, ht.le, ht⟩

end BryantBlueprint

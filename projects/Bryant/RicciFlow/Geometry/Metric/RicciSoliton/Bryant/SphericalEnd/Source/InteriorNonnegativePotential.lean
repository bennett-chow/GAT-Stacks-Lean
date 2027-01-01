/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorEmbeddedPotential
import RicciFlow.Analysis.Euclidean.CappedAmplitude

/-! # The nonnegative Hamilton excess of the Euclidean potential -/
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry.Operator RicciFlow.Analysis.Euclidean
open RicciFlow.Analysis.Entropy DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ENNReal NNReal Manifold Topology ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
  (A : E.ZoomAtlas p)
local notation "P" => ofConjugateHeatFlowSupport ν

/-- The partial finite potential above the Hamilton constant. Off the regular chart union
it is infinite, encoded by the missing finite value. -/
def ZoomAtlas.potentialExcess {s : (P).times} (j : (P).flow.Slice s → Euc 4) (y : Euc 4) :
    Option ℝ := by
  classical
  exact if y ∈ j '' A.interiorChartDomain s then some (embeddedPotential j y - E.entropy) else none

/-- The Hamilton identity bounds the actual embedded potential below on every regular chart. -/
theorem ZoomAtlas.entropy_le_embeddedPotential {s : (P).times} (hs : (s : ℝ) < 0)
    (j : (P).flow.Slice s → Euc 4) (hj : Isometry j) (y : Euc 4)
    (hy : y ∈ j '' A.interiorChartDomain s) : E.entropy ≤ embeddedPotential j y := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨i,z,rfl⟩ := mem_iUnion.mp hx
  rw [A.embeddedPotential_chart i.val hs i.2 j hj z]
  have h := A.flat_potential_gradient i.val i.2 hs j hj z
  exact sub_nonneg.mp (h ▸ mul_nonneg (neg_nonneg.mpr hs.le) (normGradSqFun_nonneg _ _ _))

theorem ZoomAtlas.potentialExcess_nonneg {s : (P).times} (hs : (s : ℝ) < 0)
    (j : (P).flow.Slice s → Euc 4) (hj : Isometry j) (x : Euc 4) (u : ℝ)
    (hu : A.potentialExcess j x = some u) : 0 ≤ u := by
  classical
  by_cases hx : x ∈ j '' A.interiorChartDomain s
  · simp only [potentialExcess,ite_eq_left hx,Option.some.injEq] at hu
    exact hu ▸ sub_nonneg.mpr (A.entropy_le_embeddedPotential hs j hj x hx)
  · simp [potentialExcess,hx] at hu

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence

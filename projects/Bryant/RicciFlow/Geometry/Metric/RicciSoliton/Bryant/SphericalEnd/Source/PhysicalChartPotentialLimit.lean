/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartLogDensity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartPotentialConvergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartKernel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalSubsequencePairs
import RicciFlow.Bamler.MetricFlow.ConvergenceChartConjugateShift

/-! # Smooth compact convergence of the original normalized Perelman potentials -/
noncomputable section
open Set Filter Topology Bamler Manifold DifferentialGeometry
open RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold ContDiff
namespace BryantBlueprint.PhysicalSourceSlabs
universe u v
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)

/-- Perelman's potential from the actual normalized original fundamental kernel. -/
def physicalPotential (j : ℕ) (z : (B.supportedPair j).flow.SpaceTime) : ℝ :=
  kernelPotential (R.physicalMetricFamily (B.index j)) (B.normalizedKernel j) z.time 0
    ((S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j))) z.point.val

/-- All spacetime chart derivatives of the actual normalized original potentials
converge to those of the distinguished four-dimensional limit potential. -/
theorem cInfLocConvergesOn_physicalPotential {ρ : ℕ → ℕ} {A J : Set ℝ} {H : ℝ≥0}
    {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
    (hS : Setting (B.subsequencePairs ρ) C J H) (K : ConvergenceChart (B.subsequencePairs ρ) C J) :
    CInfLocConvergesOn (n := K.lim.dim) {z | z.1 ∈ interior K.lim.times}
      (fun n => pullFun (K.chart n) (K.toCarrier n) (B.physicalPotential (ρ n)))
      (fun z => -Real.log (pullFun K.lim id
          (nonterminalDensity (hS.ordConnected_times none)
            (B.subsequencePairs ρ none).conjugate) z) -
        2 * Real.log (4 * Real.pi * (0 - z.1))) := by
  let U := {z : ℝ × K.lim.Carrier | z.1 ∈ interior K.lim.times}
  have ho : IsOpen U := isOpen_interior.preimage continuous_fst
  let : LocallyCompactSpace K.lim.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin K.lim.dim)) K.lim.Carrier
  have hl := (K.log_nonterminalDensity_tendsto hS).const_sub
    (fun z => -(2 * Real.log (4 * Real.pi * (0 - z.1))))
  apply CInfLocConvergesOn.congr_eventually ho hl
  · intro L hL _
    refine ⟨U,ho,hL,?_⟩
    filter_upwards [K.eventually_embedding] with n hn
    intro z hz
    have hst : z.1 ∈ (K.chart n).times := hn.1 (interior_subset hz)
    have ht₀ : z.1 < 0 := by
      have hs : z.1 ∈ interior (Iic (0 : ℝ)) := interior_mono K.lim.times_subset hz
      simpa only [interior_Iic,mem_Iio] using hs
    let φ := K.chart n
    have he := B.nonterminalDensity_eq_physicalKernel (ρ n) (φ.times_subset hst)
      ht₀ (φ.slice ⟨z.1,hst⟩ (K.toCarrier n z.2))
    simp only [SmoothConvergence.pullFun, dite_eq_left hst]
    change -Real.log _ - ((Module.finrank ℝ (Euc 4) : ℝ) / 2) * _ =
      -_ - Real.log (nonterminalDensity _ _ ⟨_,_⟩)
    rw [show ((Module.finrank ℝ (Euc 4) : ℝ) / 2) = 2 by norm_num [Euc]]
    refine (congrArg (fun w => -Real.log w - 2 * Real.log (4 * Real.pi * (0 - z.1)))
      he.symm).trans ?_
    exact (show ∀ a b : ℝ, -a - b = -b - a from fun a b => by ring) _ _
  · intro z _
    dsimp only
    ring

end BryantBlueprint.PhysicalSourceSlabs

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartMetric
import RicciFlow.Analysis.Entropy.SlicePerelmanPullback

/-! # The original weighted scalar defect in intrinsic convergence-chart coordinates

Bamler III, equation (15.71), uses Perelman's differential bracket of the
normalized logarithmic conjugate density. The bracket is natural under a
local isometry, including its dimension term and the metric Laplace operator.
-/
noncomputable section
open Set Filter Topology Bamler Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal Manifold ContDiff
namespace BryantBlueprint
universe u

/-- Naturality of Perelman's differential bracket on a local chart between
manifolds of the same Euclidean dimension. -/
theorem differentialBracket_localPull {n m : ℕ} (h : n = m) {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [TopologicalSpace N] [ChartedSpace (Euc m) N]
    [IsManifold (𝓡 m) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 m) N) (u : M → N) (hu : IsLocalDiffeomorph (𝓡 n) (𝓡 m) ∞ u)
    (f : N → ℝ) (hf : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ f) (τ : ℝ) (x : M) :
    perelmanDifferentialBracket (localPullMetric g u hu) τ (f ∘ u) x =
      perelmanDifferentialBracket g τ f (u x) := by
  subst m
  unfold perelmanDifferentialBracket
  rw [laplacian_localPull_of_contMDiffOn g u hu isOpen_univ hf.contMDiffOn x (mem_univ _),
    normGradSqFun_localPull g u hu f x (hf.mdifferentiableAt (by simp)), metricScalarAt_localPull]
  rfl

namespace PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

/-- The four-dimensional Perelman potential using the canonical distinguished
density, in any chart of a supported physical source. -/
def chartPotential (j : ℕ) (φ : (B.supportedPair j).flow.RegularChart) (t : φ.times)
    (y : φ.Carrier) : ℝ :=
  -Real.log (nonterminalDensity ordConnected_Ioc (B.supportedPair j).conjugate
    (φ.toSpaceTime (y,t))) - 2 * Real.log (4 * Real.pi * (0 - (t : ℝ)))

/-- The scalar error originally defined on the physical manifold is exactly
the absolute intrinsic chart bracket minus the original pointed Nash entropy. -/
theorem scalarBracketError_eq_chart (j : ℕ) (r : ℝ) (φ : (B.supportedPair j).flow.RegularChart)
    (t : φ.times) (ht : (t : ℝ) < 0) (x : φ.Carrier) :
    B.scalarBracketError j r (φ.toSpaceTime (x,t)) =
      |perelmanDifferentialBracket (φ.metric t) (0 - (t : ℝ)) (B.chartPotential j φ t) x -
        pointedNashEntropy (R.physicalMetricFamily (B.index j)) (B.normalizedKernel j) (0-r^2) 0
          ((S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j)))| := by
  let g := R.physicalMetricFamily (B.index j)
  let p := (S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j))
  let K := B.normalizedKernel j
  let f := kernelPotential g K t 0 p
  let π : φ.Carrier → S.Space := fun y => (φ.slice t y).val
  have hpt := φ.times_subset t.2
  have hI : Icc (t : ℝ) 0 ⊆ physicalWindow j := ordConnected_Ioc.out hpt (greatest j).1
  have hf : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ f :=
    kernelPotential_contMDiff (B.rescaled j t 0 ht hI) le_rfl ht le_rfl p
  have heq : B.chartPotential j φ t = f ∘ π := by
    funext y
    unfold chartPotential
    have hd := B.nonterminalDensity_eq_physicalKernel j hpt ht (φ.slice t y)
    change nonterminalDensity _ _ (φ.toSpaceTime (y, t)) = _ at hd
    rw [hd]
    change -Real.log (K p 0 (π y) t) - 2 * Real.log (4 * Real.pi * (0 - (t : ℝ))) =
      kernelPotential g K t 0 p (π y)
    unfold kernelPotential
    rw [show ((Module.finrank ℝ (Euc 4) : ℝ) / 2) = 2 by norm_num [Euc]]
  obtain ⟨hdim,hD,hg⟩ := B.supportedChart_pullMetric j φ t ht x
  have hbr := differentialBracket_localPull hdim (g t) π hD f hf (0 - (t : ℝ)) x
  rw [hg,← heq] at hbr
  change |perelmanDifferentialBracket (g t) (0 - (t : ℝ)) f (π x) - _| = _
  rw [hbr]

end PhysicalSourceSlabs
end BryantBlueprint

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.AncientClosedHeatLimit
import RicciFlow.VolumeDichotomy.ScalarDiagonalEntropy

/-! Actual closed-flow provenance for a noncollapsed F-limit. The Nash
entropy uses precisely the same native closed kernels as the source pairs
and correspondence. The presentation contains no geometric regularity,
soliton, splitting, or smooth-factor conclusion. -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy DifferentialGeometry
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Bona fide closed n-dimensional Ricci flows realizing a native F-limit
with a single pointed Nash lower bound at scale one. Depth tends to infinity;
individual source manifolds here are the fixed closed source manifold. -/
structure ClosedNoncollapsedLimitPresentation {h : ℝ} (hh : 0 ≤ h) (L : ℝ)
    (Q : MetricFlowPair.{u} (Iic h)) where
  depth : ℕ → ℕ
  depth_tendsto : Tendsto depth atTop atTop
  metric : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N
  ricciFlow : ∀ n, IsRicciFlowOn (metric n) (closedPoleSlab (depth n) h hh).carrier
  pole : ℕ → N
  comparison : Correspondence.{u, u}
    (fun o => (varyingFamily (fun n => closedPoleHeatPair hh (depth n) (metric n)
      (ricciFlow n) (pole n)) Q o).flow) (Iic h)
  converges : ConvergesWithinOnCompacts
    (varyingFamily (fun n => closedPoleHeatPair hh (depth n) (metric n)
      (ricciFlow n) (pole n)) Q) comparison ∅
  entropy : ∀ᶠ n in atTop,
    L ≤ pointedNashEntropy (metric n)
      (heatKernelOverOfLocallySmooth (metric n) ordConnected_Icc (ricciFlow n).locallySmooth)
      (h - 1) h (pole n)

/-- A selected actual ancient closed-flow limit, with its genuine Nash anchor,
is a presentation in the sense required by Bamler III and CMZ. The selected
source rows and the original comparison are retained exactly. -/
def AncientPoleLimit.closedNoncollapsedPresentation
    {h : ℝ} (hh : 0 ≤ h)
    (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier) (p : ℕ → N)
    (X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n)))
    (L : ℝ)
    (hN : ∀ᶠ n in atTop,
      L ≤ pointedNashEntropy (g n)
        (heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth)
        (h - 1) h (p n)) :
    ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L X.limit where
  depth := X.seq
  depth_tendsto := X.seq_strict.tendsto_atTop
  metric n := g (X.seq n)
  ricciFlow n := hg (X.seq n)
  pole n := p (X.seq n)
  comparison := X.comparison
  converges := X.normal
  entropy := X.seq_strict.tendsto_atTop.eventually hN

end RicciFlow.VolumeDichotomy

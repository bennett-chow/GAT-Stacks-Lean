/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentTail
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentFlexibleIntegral

/-! # The geometric radius-volume tail on every physical scale below R -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual ordinary spacetime curvature moment on the original closed P-star region.
The only unproved geometric input is the displayed two-branch normalized splitting
regularity. Coarse volume, sharp covering, sublevel volume and layercake are derived.
The history is exactly two physical radii, and the coefficient precedes the flow.

Reference: Bamler, *Structure theory of non-collapsed limits of Ricci flows*,
arXiv:2009.03243v2 (2021-09-21), source `RF-30-arxiv-2.tex`,
`Thm_int_curv_bounds_RF_intro` and `Thm_Quantitative_Strat`.
The slice-volume input is Bamler, *Entropy and heat kernel bounds on a Ricci flow
background*, arXiv:2008.07093v3, source `HK08-arxiv-3.tex`,
`Thm_parab_time_slice_vol`. Both references are read-only local library sources.
This module does not assert the missing normalized regularity input from h17. -/
theorem closedPast_curvature_moment_of_normalized_splitting_regularity
    (hdim : Module.finrank ℝ E = 4) {ε η c Y : ℝ}
    (hε1 : ε < 1) (hηε : η < 2 * ε)
    (hD : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hc : 0 < c)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} (R : ℝ≥0) (hR : 0 < (R : ℝ)) (p : M)
    (hK : IsEvolvingHeatKernel S.base.metric (-2 * (R : ℝ) ^ 2) 0 K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (-2 * (R : ℝ) ^ 2) 0)
    (hflow : Ioo (-2 * (R : ℝ) ^ 2) 0 ⊆ D.regular)
    (hcarrier : Icc (-2 * (R : ℝ) ^ 2) 0 ⊆ D.carrier)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (-(R : ℝ) ^ 2) 0 p)
    (hregularity : ∀ z ∈ kernelParabolicBall hK (p, 0) R, ∀ u ∈ Ioo (0 : ℝ) (η * (R : ℝ)),
      ((IsAlmostSelfsimilar S K z.2 η u z.1 ∧
          IsStronglySplit S.base.metric K z.2 η u z.1 3) ∨
        (IsAlmostSelfsimilar S K z.2 η u z.1 ∧
          IsScaleNormalizedAlmostStatic S K z.2 η u z.1 ∧
          IsStronglySplit S.base.metric K z.2 η u z.1 1)) →
        ENNReal.ofReal (c * u) ≤ curvatureRadius S z.1 z.2)
    : (∫⁻ t in Icc (-(R : ℝ) ^ 2) 0,
      comparisonSetCurvatureMass (S.base.metric t)
        (closedMomentParabolicSlice S.base.metric K R p t) ε) ≤
      ENNReal.ofReal ((closedPastCoarseVolumeConstant +
        (4 - 2 * ε) * closedPastRadiusTailConstant Y η c / (2 * ε - η)) *
        (R : ℝ) ^ (2 + 2 * ε)) := by
  apply closedPast_parabolic_curvature_integral_of_flexible_radius_volume S hS hD hreg
    K R (by exact_mod_cast hR) p hK hg hcarrier hε1 hηε
    (closedPastRadiusTailConstant_nonneg Y hη.1 hc) closedPastCoarseVolumeConstant_pos.le
  · exact closedPast_moment_region_volume_le hdim S hS K R hR p hK hg hflow hcarrier
  · intro s hs
    exact closedPast_radius_sublevel_volume_le hdim hη hc S hS R hR p hK hg hflow
      hcarrier hN hregularity hs

end RicciFlow.VolumeDichotomy

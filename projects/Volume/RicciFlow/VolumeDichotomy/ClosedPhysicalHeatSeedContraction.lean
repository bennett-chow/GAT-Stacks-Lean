/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPresentationSmoothBalls
import RicciFlow.Analysis.Heat.Evolving.HeatTestVariance

/-! # Uniform comparison of two seeds under the prescribed physical heat evolution -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlowPair RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Uniformly vanishing error in the earlier seeds stays uniformly small at all
later poles and times of the original closed flows, including the initial slice. -/
theorem original_heat_evolutions_of_uniformly_close_seeds (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
    (s : ℝ) (u v : ℕ → N → ℝ)
    (reg : ∀ᶠ i in atTop, Continuous (u i) ∧ Continuous (v i))
    (close : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x, |u i x - v i x| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t ∈ Icc s h, ∀ x,
      |kernelEvolution (P.metric (σ i)) (P.originalKernel (σ i)) s (u i) t x -
        kernelEvolution (P.metric (σ i)) (P.originalKernel (σ i)) s (v i) t x| < ε := by
  intro ε pos
  have deep := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (P.depth_tendsto.comp hσ)
  filter_upwards [reg,close _ (half_pos pos),deep.eventually_ge_atTop (-s)] with i smooth cost hi
  intro t ht x
  change -s ≤ (P.depth (σ i) : ℝ) at hi
  have start : -((P.depth (σ i) : ℝ) + 1) ≤ s := by linarith only [hi]
  have hk := P.originalKernel_on_slab (σ i)
  let μ := conjugateKernelMeasure (P.metric (σ i)) (P.originalKernel (σ i)) t x s
  let : IsProbabilityMeasure μ := hk.isProbabilityMeasure_conjugate start ht.1 ht.2 x
  have iu : Integrable (u i) μ :=
    smooth.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iv : Integrable (v i) μ :=
    smooth.2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have bound := kernelEvolution_abs_le hk start ht.1 ht.2 (smooth.1.sub smooth.2)
    (fun y => (cost y).le) x
  rw [hk.kernelEvolution_eq_integral start ht.1 ht.2 x,
    hk.kernelEvolution_eq_integral start ht.1 ht.2 x,← integral_sub iu iv]
  rw [hk.kernelEvolution_eq_integral start ht.1 ht.2 x] at bound
  exact bound.trans_lt (half_lt_self pos)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

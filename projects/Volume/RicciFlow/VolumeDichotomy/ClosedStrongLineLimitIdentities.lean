/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Operator.IntrinsicHessian
import RicciFlow.Analysis.Heat.EvolvingHeatPDE
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The three splitting identities on a prescribed limit chart

Bamler III v2, 'Thm_limit_from_strong_splitting', equation
'eq_y_infty_identities'. Fatou's lemma transfers a local lower bound for
the actual pulled-back energy. Positive limiting density and full support
of the reference chart volume give the identities at every point.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Local energy can be compared with the original closed-row integrals
before taking the limit. Only the limit density needs to be positive. -/
private theorem zero_on_open_of_vanishing_weighted_energies
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] {U : Set X} (hU : IsOpen U)
    (e w : X → ℝ) (hc : ContinuousOn e U) (he : ∀ x ∈ U, 0 ≤ e x) (hw : ∀ x ∈ U, 0 < w x)
    (A : ℕ → X → ℝ≥0∞) (hm : ∀ i, AEMeasurable (A i) (μ.restrict U))
    (hlim : ∀ x ∈ U, ENNReal.ofReal (w x * e x) ≤ liminf (fun i => A i x) atTop)
    (hzero : Tendsto (fun i => ∫⁻ x in U, A i x ∂μ) atTop (𝓝 0)) : EqOn e 0 U := by
  let d (x : X) := liminf (fun i => A i x) atTop
  have hz : ∫⁻ x in U, d x ∂μ = 0 :=
    le_antisymm ((lintegral_liminf_le' hm).trans_eq hzero.liminf_eq) bot_le
  have hd : AEMeasurable d (μ.restrict U) := AEMeasurable.liminf hm
  apply Measure.eqOn_open_of_ae_eq (μ := μ) _ hU hc continuousOn_const
  filter_upwards [(lintegral_eq_zero_iff' hd).mp hz, ae_restrict_mem (μ := μ) hU.measurableSet]
    with x hx hxU
  have hle : ENNReal.ofReal (w x * e x) ≤ 0 := (hlim x hxU).trans (le_of_eq hx)
  have hnon := he x hxU
  have hpos := hw x hxU
  have := ENNReal.ofReal_eq_zero.mp (le_antisymm hle bot_le)
  exact le_antisymm (nonpos_of_mul_nonpos_right this hpos) hnon

/-- The localized energy is the sum of the gradient Gram error and the
squared norm of the covariant Hessian of the limiting heat coordinate. -/
def strongLineChartEnergy {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (g : ℝ → SmoothRiemannianMetric (𝓡 d) M) (y : ℝ → M → ℝ) (z : ℝ × M) : ℝ :=
  |normGradSqFun (g z.1) (y z.1) z.2 - 1| +
    normSq0S (g z.1) z.2 2 (hessTensorAt (g z.1) (y z.1) z.2)

/-- Vanishing of the actual two spatial defects at a regular heat point gives
a unit gradient, zero Hessian and zero time derivative there. -/
theorem strongLine_chart_identities_of_zero_defect
    {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (D : RealTimeInterval)
    (g : ℝ → SmoothRiemannianMetric (𝓡 d) M)
    (y : ℝ → M → ℝ) (hy : IsHeatOn D (leviCivitaFamily g) y) (z : ℝ × M)
    (ht : z.1 ∈ D.regular) (H : strongLineChartEnergy g y z = 0) :
    normGradSqFun (g z.1) (y z.1) z.2 = 1 ∧ hessTensorAt (g z.1) (y z.1) z.2 = 0 ∧
      HasDerivAt (fun t => y t z.2) 0 z.1 := by
  change |_ - 1| + normSq0S _ _ 2 _ = 0 at H
  have hboth := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (normSq0S_nonneg _ _ _ _)).mp H
  have hH := (normSq0S_eq_zero_iff _ _ _ _).mp hboth.2
  refine ⟨sub_eq_zero.mp (abs_eq_zero.mp hboth.1), hH, ?_⟩
  have hL := lap_eq_hess_on (g z.1) isOpen_univ
    (hy.sliceSmooth z.1 (D.regular_subset ht)).contMDiffOn (mem_univ z.2)
  rw [hH] at hL
  have he := hy.equation z.1 ht z.2
  simp only [zero_mul, add_zero, laplacianAt_leviCivitaFamily] at he
  change HasDerivAt _ (laplacian (LeviCivita (g z.1)) (g z.1) (y z.1) z.2) z.1 at he
  rw [hL] at he
  simpa [metricTracePair0SAt, inner0S, MetricFiberData.inner] using he

/-- A smooth limiting heat coordinate is unit-gradient, parallel in space,
and stationary in time on this chart, whenever its local weighted defects
are controlled by the vanishing energies on the original rows. -/
theorem strongLine_chart_identities_of_weighted_energy
    {d : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric (𝓡 d) M)
    (y : ℝ → M → ℝ) (hy : IsHeatOn D (leviCivitaFamily g) y)
    {U : Set (ℝ × M)} (hU : IsOpen U) (ht : ∀ z ∈ U, z.1 ∈ D.regular)
    (μ : Measure (ℝ × M)) [μ.IsOpenPosMeasure] (w : ℝ × M → ℝ)
    (hw : ∀ z ∈ U, 0 < w z) (hc : ContinuousOn (strongLineChartEnergy g y) U)
    (A : ℕ → ℝ × M → ℝ≥0∞) (hm : ∀ i, AEMeasurable (A i) (μ.restrict U))
    (hlim : ∀ z ∈ U, ENNReal.ofReal (w z * strongLineChartEnergy g y z) ≤
      liminf (fun i => A i z) atTop)
    (hzero : Tendsto (fun i => ∫⁻ z in U, A i z ∂μ) atTop (𝓝 0)) :
    ∀ z ∈ U, normGradSqFun (g z.1) (y z.1) z.2 = 1 ∧
      hessTensorAt (g z.1) (y z.1) z.2 = 0 ∧
      HasDerivAt (fun t => y t z.2) 0 z.1 := by
  have hE := zero_on_open_of_vanishing_weighted_energies μ hU _ w hc
    (fun z _ => add_nonneg (abs_nonneg _) (normSq0S_nonneg _ _ _ _)) hw A hm hlim hzero
  exact fun z hz => strongLine_chart_identities_of_zero_defect D g y hy z (ht z hz) (hE hz)

end RicciFlow.VolumeDichotomy

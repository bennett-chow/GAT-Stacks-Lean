/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeed
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelBounds
import RicciFlow.Bamler.MetricFlow.RegularChartTimeSlab
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-! # Shrinking kernel concentration at the actual regular pole

The compact curvature cylinder is produced from the smooth regular chart.
Completeness of its carrier is not assumed. The conclusion concerns the
actual transition row based at the retained pole, not a distinguished law.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {J : Set ℝ} {F : MetricFlow.{u} J}

/-- Every strictly interior regular chart point admits the compact curvature
cylinder required by the native shrinking-ball concentration theorem. -/
theorem regular_chart_exists_compact_curvature_cylinder
    (hJ : J.OrdConnected) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) (t : J) (ht : (t : ℝ) ∈ φ.openTimes) :
    ∃ t₀ : J, (t₀ : ℝ) ∈ φ.times ∧ t₀ < t ∧ ∃ r : ℝ,
      0 < r ∧ (t : ℝ) - t₀ ≤ r ^ 2 ∧
      IsCompact (closure {y | riemannianEDistOf (φ.metric t) p y < ENNReal.ofReal r}) ∧
      (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t r (-((t : ℝ) - t₀)),
        CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹) := by
  obtain ⟨a, ha, hat⟩ := exists_lt_mem_times_of_mem_openTimes hJ hJl φ ht
  obtain ⟨R, hR, hK, _⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (φ.metric t) p (univ_mem : (univ : Set φ.Carrier) ∈ 𝓝 p)
  obtain ⟨C, hC, hcurv⟩ := φ.exists_curvDerivNorm_le_of_isCompact ha ht.1 hat hK
  let r := min R (min 1 (1 / (C + 1)))
  have hr : 0 < r := lt_min hR (lt_min zero_lt_one (by positivity))
  have hrR : r ≤ R := min_le_left _ _
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrc : r ≤ 1 / (C + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hrc' : r * (C + 1) ≤ 1 := (le_div_iff₀ (by linarith)).mp hrc
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hCr : C * r ^ 2 ≤ 1 := by
    have hsq : r ^ 2 ≤ r := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hC]
  have hCb : C ≤ (r ^ 2)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hr2).mpr hCr
  let a₀ := max a ((t : ℝ) - r ^ 2 / 2)
  have ha₀t : a₀ < (t : ℝ) := max_lt hat (by linarith [hr2])
  have haa₀ : a ≤ a₀ := le_max_left _ _
  have ha₀ : a₀ ∈ φ.times := φ.ordConnected_times.out ha ht.1 ⟨haa₀, ha₀t.le⟩
  have hgap : (t : ℝ) - a₀ ≤ r ^ 2 := by
    have h := le_max_right a ((t : ℝ) - r ^ 2 / 2)
    change (t : ℝ) - r ^ 2 / 2 ≤ a₀ at h
    linarith
  have hball : {y | riemannianEDistOf (φ.metric t) p y < ENNReal.ofReal r} ⊆
      riemannianClosedBallOf (φ.metric t) p R := by
    intro y hy
    exact hy.le.trans (ENNReal.ofReal_le_ofReal hrR)
  have hclosure : closure {y | riemannianEDistOf (φ.metric t) p y < ENNReal.ofReal r} ⊆
      riemannianClosedBallOf (φ.metric t) p R :=
    closure_minimal hball (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
  refine ⟨⟨a₀, φ.times_subset ha₀⟩, ha₀, ha₀t, r, hr, hgap,
    hK.of_isClosed_subset isClosed_closure hclosure, ?_⟩
  intro z hz
  have hz' : z ∈ Icc a₀ (t : ℝ) ×ˢ
      {y | riemannianEDistOf (φ.metric t) p y < ENNReal.ofReal r} := by
    simpa only [StdParabolic.parabolicNbhd,
      show (t : ℝ) + -((t : ℝ) - a₀) = a₀ by ring, uIcc_of_ge ha₀t.le] using hz
  exact (hcurv z.1 ⟨haa₀.trans hz'.1.1, hz'.1.2⟩ z.2 (hball hz'.2)).trans hCb

/-- Native small-age concentration, with every local cylinder premise supplied
by the same intrinsically smooth comparison chart. -/
theorem regular_pole_exists_shrinking_kernel_ball_concentration
    (hJ : J.OrdConnected) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic)
    (φ : F.RegularChart) (p : φ.Carrier) (t : J) (ht : (t : ℝ) ∈ φ.openTimes)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ (s : J) (hs : (s : ℝ) ∈ φ.times) (hst : s < t), (t : ℝ) - τ₀ < s →
        1 - ENNReal.ofReal ε ≤ F.kernel s t hst.le (φ.slice ⟨t, ht.1⟩ p)
          (φ.slice ⟨s, hs⟩ ''
            riemannianBallOf (φ.metric s) p (D * Real.sqrt ((t : ℝ) - s))) := by
  obtain ⟨D, hD, hcon⟩ := RegularChart.exists_kernel_image_ball_ge_one_sub φ.dim H hε
  obtain ⟨t₀, ht₀, ht₀t, r, hr, hgap, hcpt, hcurv⟩ :=
    regular_chart_exists_compact_curvature_cylinder hJ hJl φ p t ht
  obtain ⟨τ₀, hτ₀, hmass⟩ := hcon F hJ hJl hH hai φ rfl p t₀ t ht₀ ht.1 ht₀t
    hr hgap hcpt hcurv
  exact ⟨D, hD, τ₀, hτ₀, hmass⟩

end RicciFlow.VolumeDichotomy.Closing

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.PointVolume
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integrals supported on shrinking four-dimensional chart balls -/

noncomputable section
open Set Filter Metric Manifold Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace BryantOrbifold.Chart
variable {X : Type*} [TopologicalSpace X] (c : Chart X)
private local instance : MeasurableSpace c.Domain := borel c.Domain
private local instance : BorelSpace c.Domain := ⟨rfl⟩
private local instance : LocallyCompactSpace c.Domain := ChartedSpace.locallyCompactSpace V _
local notation "volChart" => riemannianVolumeMeasure model c.Domain

/-- A family supported in shrinking coordinate balls has vanishing integrals
when multiplication by the fourth power of the radius makes it uniformly small. -/
theorem tendsto_integral_small_ball (g : SmoothRiemannianMetric model c.Domain)
    (F : ℝ → c.Domain → ℝ) (hz : ∀ {r : ℝ}, 0 < r → ∀ z, 2 * r < ‖z.val‖ → F r z = 0)
    (hsmall : ∀ t : ℝ, 0 < t → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ z : c.Domain, ‖z.val‖ ≤ 2 * r → r^4 * |F r z| ≤ t) :
    Tendsto (fun r => ∫ z, F r z ∂volChart g) (𝓝[>] 0) (𝓝 0) := by
  let _ : IsFiniteMeasureOnCompacts (volChart g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨K, hK, hvol⟩ := c.small_ball_volume g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := ε / (16 * (K + 1))
  have ht : 0 < t := div_pos hε (by positivity)
  filter_upwards [hsmall t ht, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (show 0 < c.radius/4 by
      linarith [c.radius_pos]))] with r hr hrpos hrlt
  change 0 < r at hrpos
  change r < c.radius / 4 at hrlt
  let B := {z : c.Domain | ‖z.val‖ ≤ 2 * r}
  have hc : IsCompact B := by
    change IsCompact ((Subtype.val : c.Domain → V) ⁻¹' {v : V | ‖v‖ ≤ 2 * r})
    have he : {v : V | ‖v‖ ≤ 2 * r} = closedBall 0 (2 * r) := by
      ext v
      simp only [mem_ofPred_eq, mem_closedBall, dist_zero_right]
    rw [he]
    apply IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall _ _)
    intro v hv
    have hv' : ‖v‖ ≤ 2 * r := by simpa only [mem_closedBall, dist_zero_right] using hv
    exact ⟨⟨v, mem_ball_zero_iff.mpr (by linarith [c.radius_pos])⟩, rfl⟩
  rw [dist_zero_right, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := B) (fun z h => hz hrpos z (lt_of_not_ge h))]
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volChart g) (f := F r)
    (s := B) hc.measure_lt_top (C := t/r^4) fun z h => by
      rw [Real.norm_eq_abs, le_div_iff₀ (pow_pos hrpos 4), mul_comm]
      exact hr z h
  have hV := hvol (r := 2 * r) (by positivity) (by linarith)
  refine hi.trans_lt ((mul_le_mul_of_nonneg_left hV (div_nonneg ht.le (by positivity))).trans_lt ?_)
  change ε / (16 * (K + 1)) / r ^ 4 * (K * (2 * r) ^ 4) < ε
  field_simp
  nlinarith [pow_pos hrpos 4, mul_pos hε (pow_pos hrpos 4)]

/-- Neighborhood statements at the center of the radius-point product hold
uniformly over every sufficiently small positive radius and its double ball. -/
theorem eventually_small_ball {P : ℝ × c.Domain → Prop}
    (hP : ∀ᶠ y in 𝓝 ((0 : ℝ), c.origin), P y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z : c.Domain, ‖z.val‖ ≤ 2 * r → P (r, z) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hP
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds (show 0 < δ/2 by linarith))] with r hr hrδ
  change 0 < r at hr
  change r < δ / 2 at hrδ
  intro z hz
  apply hball
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_pos hr]
  refine ⟨by linarith, ?_⟩
  change dist z.val 0 < δ
  rw [dist_zero_right]
  linarith

end BryantOrbifold.Chart

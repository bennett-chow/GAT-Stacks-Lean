/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Chart
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Evaluation
import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph

/-! # Four-dimensional volume growth near the center of a uniformizing ball -/

noncomputable section
open Set Filter Metric Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace BryantOrbifold.Chart
variable {X : Type*} [TopologicalSpace X] (c : Chart X)
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace c.Domain := borel c.Domain
private local instance : BorelSpace c.Domain := ⟨rfl⟩
private local instance : LocallyCompactSpace c.Domain := ChartedSpace.locallyCompactSpace V _
local notation "μ" => riemannianVolumeMeasure model c.Domain

/-- The volume of a coordinate ball of radius `r` in the smooth lift is at most
a chart-dependent constant times `r⁴`. -/
theorem small_ball_volume (g : SmoothRiemannianMetric model c.Domain) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {r : ℝ}, 0 ≤ r → r ≤ c.radius / 2 →
      (μ g).real {z : c.Domain | ‖z.val‖ ≤ r} ≤ K*r^4 := by
  let U := ballOpen c.radius
  let d := (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph model U ⟨c.origin⟩).symm
  let e : PartialDiffeomorph model model V c.Domain 1 := {
    toPartialEquiv := d.toPartialEquiv
    open_source := d.open_source
    open_target := d.open_target
    contMDiffOn_toFun := d.contMDiffOn_toFun.of_le (by simp)
    contMDiffOn_invFun := d.contMDiffOn_invFun.of_le (by simp) }
  have hsrc : e.source = (U : Set V) :=
    DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target model U ⟨c.origin⟩
  have hK : closedBall (0 : V) (c.radius/2) ⊆ e.source := by
    rw [hsrc]
    exact closedBall_subset_ball (half_lt_self c.radius_pos)
  have hd := continuousOn_paramDensity g e.open_source e.contMDiffOn_toFun
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) (c.radius/2)).bddAbove_image (hd.mono hK)
  let ν := modelHaar (E := V)
  refine ⟨max C 0 * ν.real (ball 0 1), mul_nonneg (le_max_right ..) measureReal_nonneg, ?_⟩
  intro r hr hr'
  let B := closedBall (0 : V) r
  have hBs : B ⊆ e.source := (closedBall_subset_closedBall hr').trans hK
  have him : e '' B = {z : c.Domain | ‖z.val‖ ≤ r} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hu : y ∈ (U : Set V) := by simpa only [hsrc] using hBs hy
      have he : e y = ⟨y, hu⟩ :=
        DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply model U _ hu
      change ‖(e y).val‖ ≤ r
      rw [he]
      simpa only [B, mem_closedBall, dist_zero_right] using hy
    · intro hz
      change ‖z.val‖ ≤ r at hz
      have hmem : z.val ∈ B := by simpa only [B, mem_closedBall, dist_zero_right] using hz
      exact ⟨z.val, hmem, DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply
        model U _ z.property⟩
  have hle : (μ g) (e '' B) ≤ ENNReal.ofReal (max C 0) * ν B := by
    rw [riemannianVolumeMeasure_image_param_eq g e measurableSet_closedBall hBs,
      ← setLIntegral_const]
    apply setLIntegral_mono' measurableSet_closedBall
    intro y hy
    exact ENNReal.ofReal_le_ofReal ((hC ⟨y, closedBall_subset_closedBall hr' hy, rfl⟩).trans
      (le_max_left _ _))
  have hb := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_closedBall _ _).measure_ne_top) hle
  change (μ g).real (e '' B) ≤ _ at hb
  rw [him, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right ..)] at hb
  have hvol := Measure.addHaar_real_closedBall ν (0 : V) hr
  rw [show Module.finrank ℝ V = 4 from finrank_euclideanSpace_fin] at hvol
  change _ ≤ max C 0 * ν.real B at hb
  rw [show ν.real B = _ from hvol] at hb
  exact hb.trans_eq (by ring)

end BryantOrbifold.Chart

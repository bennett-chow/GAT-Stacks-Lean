/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarGramModel

/-! # Potential, domain, and scalar limits at arbitrary moving chart points -/

noncomputable section
open Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

theorem moving_potential_eq (C : NormalEndChart g f) {R t : ℝ} {x : Cart} (hx : x ≠ 0)
    (hs : C.start < movingHeight R t (Real.log ‖x‖)) :
    f (normalMovingMap C R t x) = movingHeight R t (Real.log ‖x‖) := by
  rw [normalMovingMap, logPolarMap_eq]
  exact C.potential_ray hs (NormalEndChart.norm_radialDirection (norm_pos_iff.mpr hx))

theorem eventually_moving_levels (C : NormalEndChart g f) {ι : Type*} {L : Filter ι}
    {R t : ι → ℝ} {y : ι → Cart} {T a b : ℝ} {Y : Cart}
    (hR : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T)) (hy : Tendsto y L (𝓝 Y))
    (hT : T < 1) (hY : Y ≠ 0) (ha : a < 1 - T) (hb : 1 - T < b) :
    ∀ᶠ i in L, 0 < R i ∧ y i ≠ 0 ∧ C.start < movingHeight (R i) (t i) (Real.log ‖y i‖) ∧
      a * R i ≤ f (normalMovingMap C (R i) (t i) (y i)) ∧
      f (normalMovingMap C (R i) (t i) (y i)) ≤ b * R i := by
  have hz := (Real.continuousAt_log (norm_ne_zero_iff.mpr hY)).tendsto.comp hy.norm
  obtain ⟨hc,hs⟩ := movingHeight_asymptotics hR ht hz hT
  filter_upwards [hR.eventually_gt_atTop 0, hy.eventually_ne hY, hs.eventually_gt_atTop C.start,
    hc.eventually (lt_mem_nhds ha), hc.eventually (gt_mem_nhds hb)] with i hi hyi hsi hl hu
  rw [moving_potential_eq C hyi hsi]
  exact ⟨hi,hyi,hsi,((lt_div_iff₀ hi).mp hl).le,((div_lt_iff₀ hi).mp hu).le⟩

theorem tendsto_moving_scalar_zero (C : NormalEndChart g f)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {ι : Type*} {L : Filter ι} {R t : ι → ℝ} {y : ι → Cart} {T : ℝ} {Y : Cart}
    (hR : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T)) (hy : Tendsto y L (𝓝 Y))
    (hT : T < 1) (hY : Y ≠ 0) :
    Tendsto (fun i => metricScalarAt g (normalMovingMap C (R i) (t i) (y i))) L (𝓝 0) := by
  have hz := (Real.continuousAt_log (norm_ne_zero_iff.mpr hY)).tendsto.comp hy.norm
  obtain ⟨_,hs⟩ := movingHeight_asymptotics hR ht hz hT
  apply (C.scalar_zero_of_leading hscalar).comp
  apply tendsto_comap_iff.mpr
  apply hs.congr'
  filter_upwards [hs.eventually_gt_atTop 0,hy.eventually_ne hY] with i hi hi'
  exact (norm_radialMap (σ := fun a => movingHeight (R i) (t i) (Real.log a))
    (norm_pos_iff.mpr hi') hi.le).symm

/-- Removing a filter-negligible set of scales preserves all moving derivative bounds. -/
theorem MovingJetBound.of_subtype {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : Filter ι} {p : ι → E} {s : Set ι}
    {n : ℕ} {u : ι → E → F} (hs : s ∈ L)
    (h : MovingJetBound (comap ((↑) : s → ι) L) (p ∘ (↑)) n (fun i => u i.val)) :
    MovingJetBound L p n u := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,?_⟩
  obtain ⟨U,hU,hU'⟩ := h
  filter_upwards [hs,hU] with i hi hUi
  exact hU' (show (⟨i,hi⟩ : s) ∈ ((↑) : s → ι) ⁻¹' U from hUi)

end BryantLaw

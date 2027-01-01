/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.CenterScaleEscape
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedSlabPoints

/-!
# Spatial localization from a sweep by heat-center collars

A cover outside one compact set by the controlled portions of H-center necks gives
the original all-center scalar-radius chart theorem. The selected centers may jump.
Their overlap prevents a compact range of backward times from accounting for an
escaping sequence of physical points. After the scale parameters escape, ordinary
marked convergence at the H-centers gives recentered charts at the sampled points.
-/

noncomputable section
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry BryantLaw
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {X T : Type*} [MetricSpace X]
  [ProperSpace X] [TopologicalSpace T]

/-- A cover of the physical exterior by controlled regions of heat-center collars gives
pointed scalar-radius jets at *every* escaping sequence. Smooth convergence is tested
only along sequences of the original center parameters. -/
theorem scalarCylinderCharts_of_marked_center_sweep (i₀ : T) (j : M → X)
    (z : T → X) (r R : T → ℝ) (hr : Continuous r) (hR : Continuous R)
    (ho : ∀ i, ∀ᶠ l in 𝓝 i, (ball (z i) (r i) ∩ ball (z l) (r l)).Nonempty)
    (U : T → Set M) (hU : ∀ i, MapsTo j (U i) (ball (z i) (R i)))
    {K : Set X} (hK : IsCompact K) (hcover : ∀ p : M, j p ∉ K → ∃ i, p ∈ U i)
    (hcenters : ∀ t : ℕ → T, Tendsto t atTop (cocompact T) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ D : MarkedRoundCylinderConvergence g,
        ∀ᶠ n in atTop, U (t (σ n)) ⊆ D.chart n '' (univ ×ˢ Icc (-1 : ℝ) 1)) :
    HasSubsequentialScalarCylinderCharts g (comap j (cocompact X)) id := by
  classical
  intro p hp
  have hp' : Tendsto (j ∘ p) atTop (cocompact X) := tendsto_comap_iff.mp hp
  let t (n : ℕ) : T := if h : ∃ i, p n ∈ U i then h.choose else i₀
  have ht : ∀ᶠ n in atTop, p n ∈ U (t n) := by
    filter_upwards [hp'.eventually hK.compl_mem_cocompact] with n hn
    have h := hcover (p n) hn
    simpa only [t,dite_eq_left h] using h.choose_spec
  have hesc := tendsto_parameters_of_escaping_center_balls z r R hr hR ho hp'
    (ht.mono fun n hn => hU _ hn)
  obtain ⟨σ,hσ,D,hD⟩ := hcenters t hesc
  have hslab : ∀ᶠ n in atTop, p (σ n) ∈ D.chart n '' (univ ×ˢ Icc (-1 : ℝ) 1) := by
    filter_upwards [hD,hσ.tendsto_atTop.eventually ht] with n h₁ h₂ using h₁ h₂
  obtain ⟨κ,hκ,hcharts⟩ := D.exists_pointedScalarCharts_on_middle_slabs hslab
  exact ⟨σ ∘ κ,hσ.comp hκ,hcharts⟩

end BryantBlueprint.SphericalEnd

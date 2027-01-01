/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.InverseMetric

/-! Smooth Euclidean inverse comparisons with a uniform error in the full pullback metric. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {J : Type*} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
local notation "E" => Coordinates n

theorem RegularChartFamily.inverse_smooth_and_metric {C : RegularChartFamily J E M g}
    {L : Set E} {i : ℕ} {e : OpenPartialHomeomorph E (M i)} {p : M i → E}
    (hp : ContMDiff (𝓡 n) (𝓡 n) ∞ p) (hinv : (e.symm : M i → E) = p)
    (htarget : e.target = C.sourceWindow L i) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ j, ∀ z ∈ C.compactWindow L j, ∀ v w : E,
      |⟪fderiv ℝ (p ∘ C.chart j i) z v, fderiv ℝ (p ∘ C.chart j i) z w⟫_ℝ -
        Geometry.pullbackMetricCoefficients (g i) (C.chart j i) z v w| ≤
          min (1 / 16) (ε / 16) * ‖v‖ * ‖w‖) :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source ∧ ∀ y ∈ e.source, ∀ u v : E,
      |Geometry.pullbackMetricCoefficients (g i) e y u v - ⟪u, v⟫_ℝ| ≤ ε * ‖u‖ * ‖v‖ := by
  suffices h : ∀ y ∈ e.source, ContMDiffAt (𝓡 n) (𝓡 n) ∞ e y ∧ ∀ u v : E,
      |Geometry.pullbackMetricCoefficients (g i) e y u v - ⟪u, v⟫_ℝ| ≤ ε * ‖u‖ * ‖v‖ from
    ⟨fun y hy => (h y hy).1.contMDiffWithinAt, fun y hy => (h y hy).2⟩
  intro y hy
  obtain ⟨j, z, hz, hzy⟩ := mem_iUnion.mp (htarget ▸ e.map_source hy : e y ∈ C.sourceWindow L i)
  let φ := C.chart j i
  let A := fderiv ℝ (p ∘ φ) z
  let Q := Geometry.pullbackMetricCoefficients (g i) φ z
  have hzK := C.openWindow_subset j hz
  have hzm := C.compactWindow_subset j hzK
  have hzr := ball_subset_ball ((C.middle_lt j).le.trans (C.outer_le j)) hzm
  have hs := (C.harmonic j i).chart.smooth.contMDiffAt (isOpen_ball.mem_nhds hzr)
  have hh (v w : E) : |⟪A v, A w⟫_ℝ - Q v w| ≤ min (1 / 16) (ε / 16) * ‖v‖ * ‖w‖ :=
    hb j z hzK v w
  obtain ⟨hbij, hnorm⟩ := bijective_and_norm_le_of_strain (A := A) (Q := Q)
    (fun v => (C.harmonic j i).ellipticity.lower z hzr v) (fun v => (hh v v).trans (by
      gcongr; exact min_le_left ..))
  have hdiff := isLocalDiffeomorphAt_of_surjective_param_deriv hp hs hbij.surjective
  rw [hzy] at hdiff
  have he := contMDiffAt_inverse_of_localDiffeomorph hinv hy hdiff
  refine ⟨he, fun u v => ?_⟩
  obtain ⟨a, rfl⟩ := hbij.surjective u
  obtain ⟨b, rfl⟩ := hbij.surjective v
  have hyz : (p ∘ φ) z = y := by
    change p (C.chart j i z) = y
    rw [hzy, ← hinv]; exact e.left_inv hy
  have heq : e ∘ (p ∘ φ) =ᶠ[𝓝 z] φ := by
    have hx : φ z ∈ e.target := hzy ▸ e.map_source hy
    filter_upwards [hs.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hx)] with t ht
    exact hinv ▸ e.right_inv ht
  have hQ := Geometry.pullbackMetricCoefficients_fderiv_of_eventuallyEq (g i)
    (C.source_comp_differentiableAt hp j hzm) (hyz.symm ▸ he.mdifferentiableAt (by simp)) heq a b
  change Geometry.pullbackMetricCoefficients (g i) e ((p ∘ φ) z) (A a) (A b) = Q a b at hQ
  rw [hyz] at hQ
  rw [hQ, abs_sub_comm]
  calc
    _ ≤ min (1 / 16) (ε / 16) * ‖a‖ * ‖b‖ := hh a b
    _ ≤ (ε / 16) * (4 * ‖A a‖) * (4 * ‖A b‖) := by
      gcongr
      · exact min_le_right ..
      · exact hnorm a
      · exact hnorm b
    _ = _ := by ring

end DifferentialGeometry.HarmonicRadius

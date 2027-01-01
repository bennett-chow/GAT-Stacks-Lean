/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.Inverse

/-! Stability of Euclidean pullback metrics under the first-jet convergence of comparison maps. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.HarmonicRadius

theorem abs_inner_map_sub_inner_map_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (A B : V →L[ℝ] W) (v w : V) :
    |⟪A v, A w⟫_ℝ - ⟪B v, B w⟫_ℝ| ≤ (‖A‖ + ‖B‖) * ‖A - B‖ * ‖v‖ * ‖w‖ := by
  calc
    _ = |⟪(A - B) v, A w⟫_ℝ + ⟪B v, (A - B) w⟫_ℝ| := by
      simp only [sub_apply, inner_sub_left, inner_sub_right]; ring_nf
    _ ≤ ‖(A - B) v‖ * ‖A w‖ + ‖B v‖ * ‖(A - B) w‖ :=
      (abs_add_le ..).trans (add_le_add (abs_real_inner_le_norm ..) (abs_real_inner_le_norm ..))
    _ ≤ (‖A - B‖ * ‖v‖) * (‖A‖ * ‖w‖) + (‖B‖ * ‖v‖) * (‖A - B‖ * ‖w‖) := by
      gcongr <;> apply ContinuousLinearMap.le_opNorm
    _ = _ := by ring

variable {n : ℕ} {J : Type*} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
local notation "E" => Coordinates n

/-- In each common parameter disk the original metrics tend to the metric induced by
the limiting Euclidean parameterization. -/
def RegularChartFamily.HasEuclideanMetric (C : RegularChartFamily J E M g) : Prop :=
  ∀ j, ∀ ε > 0, ∀ᶠ i in atTop, ∀ z ∈ closedBall 0 (C.middle j), ∀ v w : E,
    |⟪fderiv ℝ (C.model j) z v, fderiv ℝ (C.model j) z w⟫_ℝ -
      Geometry.pullbackMetricCoefficients (g i) (C.chart j i) z v w| ≤ ε * ‖v‖ * ‖w‖

theorem RegularChartFamily.HasComparisonJets.eventually_euclidean_strain [Finite J]
    {C : RegularChartFamily J E M g} {f : ∀ i, M i → E} {H : E → E} {O L : Set E}
    (h : C.HasComparisonJets f H) (hmetric : C.HasEuclideanMetric) (ho : IsOpen O)
    (hEq : EqOn H id O) (hL : IsCompact L) (hLO : L ⊆ O) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ j, ∀ z ∈ C.compactWindow L j, ∀ v w : E,
      |⟪fderiv ℝ (f i ∘ C.chart j i) z v, fderiv ℝ (f i ∘ C.chart j i) z w⟫_ℝ -
        Geometry.pullbackMetricCoefficients (g i) (C.chart j i) z v w| ≤ ε * ‖v‖ * ‖w‖ := by
  apply eventually_all.mpr
  intro j
  let K := C.compactWindow L j
  have hK := C.isCompact_compactWindow hL j
  have hKm : K ⊆ ball 0 (C.middle j) := C.compactWindow_subset j
  have hsrc : K ⊆ (C.model j).source :=
    C.source_eq j ▸ hKm.trans (ball_subset_ball (C.middle_lt j).le)
  have hd : ContinuousOn (fderiv ℝ (C.model j)) K := fun z hz =>
    ((contMDiffAt_iff_contDiffAt.mp ((C.smooth j).contMDiffAt
      ((C.model j).open_source.mem_nhds (hsrc hz)))).fderiv_right (m := 1)
      (by simp)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hd
  let b := max 1 B
  have hb : 1 ≤ b := le_max_left ..
  have hb' : 0 < 2 * b + 1 := by linarith
  let δ := min 1 (ε / (2 * (2 * b + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hD := (h.first j K hK hKm).congr_right (g := fderiv ℝ (C.model j)) (by
    intro z hz
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [((C.model j).continuousAt (hsrc hz)).preimage_mem_nhds
      (ho.mem_nhds (hLO hz.2))] with t ht
    exact hEq ht)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hD δ hδ, hmetric j (ε / 2) (by positivity)]
    with i hi hm
  intro z hz v w
  let A := fderiv ℝ (f i ∘ C.chart j i) z
  let T := fderiv ℝ (C.model j) z
  have hdist : ‖A - T‖ ≤ δ := by simpa [A, T, dist_eq_norm, norm_sub_rev] using (hi z hz).le
  have hT : ‖T‖ ≤ b := (hB z hz).trans (le_max_right ..)
  have hA : ‖A‖ ≤ b + 1 := by
    have ht := norm_add_le (A - T) T
    rw [sub_add_cancel] at ht
    linarith [min_le_left 1 (ε / (2 * (2 * b + 1)))]
  have hsmall : (‖A‖ + ‖T‖) * ‖A - T‖ ≤ ε / 2 := calc
    _ ≤ (2 * b + 1) * (ε / (2 * (2 * b + 1))) := by
      apply mul_le_mul _ (hdist.trans (min_le_right ..)) (norm_nonneg _) hb'.le
      linarith
    _ = ε / 2 := by field_simp
  have ht := abs_inner_map_sub_inner_map_le A T v w
  have hm' := hm z (ball_subset_closedBall (hKm hz)) v w
  calc
    _ ≤ |⟪A v, A w⟫_ℝ - ⟪T v, T w⟫_ℝ| + |⟪T v, T w⟫_ℝ - _| := abs_sub_le ..
    _ ≤ (ε / 2) * ‖v‖ * ‖w‖ + (ε / 2) * ‖v‖ * ‖w‖ :=
      add_le_add (ht.trans (by gcongr)) hm'
    _ = _ := by ring

end DifferentialGeometry.HarmonicRadius

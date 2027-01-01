/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellEmbedding.ParameterStrain

/-! Intrinsic metric comparison for the smooth inverse on the whole buffered window. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry
variable {n : ℕ} {N : Type*} [MetricSpace N] [ChartedSpace (Coordinates n) N]
  [IsManifold (𝓡 n) ∞ N] {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
  {J : Type*} {C : RegularChartFamily J N M g}
local notation "E" => Coordinates n

/-- Bilinear metric error, normalized by the intrinsic norms of both model arguments. -/
def IsMetricApproximation {V : Type*} [TopologicalSpace V] [ChartedSpace (Coordinates n) V]
    [IsManifold (𝓡 n) ∞ V] (q : SmoothRiemannianMetric (𝓡 n) N)
    (g : SmoothRiemannianMetric (𝓡 n) V) (e : PartialDiffeomorph (𝓡 n) (𝓡 n) N V ∞)
    (ε : ℝ) : Prop :=
  ∀ y ∈ e.source, ∀ u v : TangentSpace (𝓡 n) y,
    |g.inner (e y) (mfderiv (𝓡 n) (𝓡 n) e y u) (mfderiv (𝓡 n) (𝓡 n) e y v) -
      q.inner y u v| ≤ ε * Real.sqrt (q.inner y u u) * Real.sqrt (q.inner y v v)

theorem RegularChartFamily.isMetricApproximation_of_chart_strain
    (q : SmoothRiemannianMetric (𝓡 n) N) {i : ℕ} (e : PartialDiffeomorph (𝓡 n) (𝓡 n) N (M i) ∞)
    {L : Set N} (ht : e.target = C.sourceWindow L i) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ j, ∀ z ∈ C.compactWindow L j, ∀ v w : E,
      |pullbackMetricCoefficients q (e.symm ∘ C.chart j i) z v w -
        pullbackMetricCoefficients (g i) (C.chart j i) z v w| ≤
        min (1/16) (ε/16) * ‖v‖ * ‖w‖) : IsMetricApproximation q (g i) e ε := by
  intro y hy u v
  obtain ⟨j,z,hz,hzy⟩ := mem_iUnion.mp (ht ▸ e.map_source hy : e y ∈ C.sourceWindow L i)
  let φ := C.chart j i
  let f := e.symm ∘ φ
  have hx : φ z ∈ e.target := hzy ▸ e.map_source hy
  have hfy : f z = y := by
    change e.symm (C.chart j i z) = y
    rw [hzy]
    exact e.left_inv hy
  let A : E →L[ℝ] E := mfderiv (𝓡 n) (𝓡 n) f z
  have hzm := C.compactWindow_subset j (C.openWindow_subset j hz)
  have hzr := ball_subset_ball ((C.middle_lt j).le.trans (C.outer_le j)) hzm
  have hφ := (C.harmonic j i).chart.smooth.contMDiffAt (isOpen_ball.mem_nhds hzr)
  have hf := (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds hx)).comp _ hφ
  have hnear : e ∘ f =ᶠ[𝓝 z] φ := by
    filter_upwards [hφ.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hx)] with t ht'
    exact e.right_inv ht'
  have hder := (mfderiv_comp z
    ((e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds (e.map_target hx))).mdifferentiableAt
      (by simp)) (hf.mdifferentiableAt (by simp))).symm.trans hnear.mfderiv_eq
  have hh (a b : E) : |q.inner y (A a) (A b) -
      pullbackMetricCoefficients (g i) φ z a b| ≤ min (1/16) (ε/16) * ‖a‖ * ‖b‖ := by
    rw [← hfy]
    exact h j z (C.openWindow_subset j hz) a b
  have hnorm (a : E) : ‖a‖ ≤ 4 * Real.sqrt (q.inner y (A a) (A a)) := by
    have h1 := (abs_le.mp (hh a a)).1
    have h2 := (C.harmonic j i).ellipticity.lower z hzr a
    have h3 : min (1/16 : ℝ) (ε/16)*‖a‖*‖a‖ ≤ (1/16 : ℝ)*‖a‖*‖a‖ := by
      gcongr; exact min_le_left ..
    have h4 : ‖a‖ / 4 ≤ Real.sqrt (q.inner y (A a) (A a)) :=
      Real.le_sqrt_of_sq_le (by
        change _ ≤ pullbackMetricCoefficients (g i) φ z a a at h2
        nlinarith)
    linarith
  have hinj : Injective A := by
    intro a b heq
    have hz₀ := hnorm (a-b)
    rw [map_sub,heq,sub_self] at hz₀
    have hzero : q.inner y (0:E) (0:E) = 0 := map_zero ((q.inner y : E →L[ℝ] E →L[ℝ] ℝ) 0)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [hzero,Real.sqrt_zero,mul_zero]
      using hz₀))
  have hsur : Surjective A := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hinj
  obtain ⟨a, rfl⟩ := hsur u
  obtain ⟨b, rfl⟩ := hsur v
  have hA (w : E) : mfderiv (𝓡 n) (𝓡 n) e y (A w) = mfderiv (𝓡 n) (𝓡 n) φ z w := by
    rw [← hfy]
    exact DFunLike.congr_fun hder w
  rw [hA,hA,← hzy,abs_sub_comm]
  calc
    _ ≤ min (1/16 : ℝ) (ε/16) * ‖a‖ * ‖b‖ := hh a b
    _ ≤ (ε/16) * (4 * Real.sqrt (q.inner y (A a) (A a))) *
        (4 * Real.sqrt (q.inner y (A b) (A b))) := by
      gcongr
      · exact min_le_right ..
      · exact hnorm a
      · exact hnorm b
    _ = _ := by ring

end DifferentialGeometry.HarmonicRadius

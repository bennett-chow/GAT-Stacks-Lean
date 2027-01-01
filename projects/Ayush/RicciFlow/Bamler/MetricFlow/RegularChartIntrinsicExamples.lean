/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartIntrinsic
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicExamples

/-!
# The chart intrinsic step and ball agreement at one time: non-vacuity

Examples for `RegularChartIntrinsic` (Bamler, *Compactness theory of the space of super Ricci
flows*, Inventiones 2023, Lemma 9.19; blueprint bp919, nodes S0, S5 and S6).

- At an intrinsic left-accumulation time `t ∈ openTimes φ` of an arbitrary regular chart, the
  chart intrinsic step and the bridge to the printed conclusion together give
  `d_{g_t}(φ_t(p), y) = d_t(φ_t(p), y)` on `B(φ_t(p), ρ)` and `φ_t(B_{g'_t}(p, ρ)) = B(φ_t(p), ρ)`
  (the R-AIR1 reviewer's consumer `a4_printed`).
- On the shrinking round sphere (`sphereFlow`, intrinsic at every time, with the identity chart
  `sphereChart`): chart balls agree at every time and radius, and give the printed conclusions;
  ball agreement holds at every time; the chart intrinsic step applies to every point of every
  slice (the sphere is compact); and `H`-centers exist and enter every chart neighbourhood.
-/

open Set Filter Topology
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

section Printed

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **The printed conclusion at intrinsic times**: at an intrinsic left-accumulation time
`t ∈ openTimes φ`, if `B_{g'_t}(p, ρ)` lies in a compact set, then
`d_{g_t}(φ_t(p), y) = d_t(φ_t(p), y)` whenever `d_t(φ_t(p), y) < ρ`, and
`φ_t(B_{g'_t}(p, ρ)) = B(φ_t(p), ρ)`. -/
example (φ : F.RegularChart) {t : I} (ht : (t : ℝ) ∈ φ.openTimes)
    (hacc : IsLeftAccumulationTime I t) (hint : F.IsIntrinsicAt t) {p : φ.Carrier} {ρ : ℝ}
    {K : Set φ.Carrier} (hK : IsCompact K) (hball : riemannianBallOf (φ.metric t) p ρ ⊆ K) :
    (∀ y : F.Slice t, edist (φ.slice ⟨t, ht.1⟩ p) y < ENNReal.ofReal ρ →
      F.regularSliceEDist t (φ.slice ⟨t, ht.1⟩ p) y = edist (φ.slice ⟨t, ht.1⟩ p) y) ∧
    φ.slice ⟨t, ht.1⟩ '' riemannianBallOf (φ.metric t) p ρ =
      Metric.ball (φ.slice ⟨t, ht.1⟩ p) ρ :=
  have h := φ.chartBallsAgreeAt_of_isIntrinsicAt hacc hint p ρ
  ⟨fun _ hy => h.regularSliceEDist_eq_edist ht le_rfl hK hball hy,
    h.image_riemannianBallOf ht.1 le_rfl hK hball⟩

end Printed

section Sphere

open Bamler.SmoothFlow Bamler.SmoothFlow.ShrinkingRoundSphere

/-- Every time of `(-∞, 0)` is a left-accumulation time. -/
private theorem isLeftAccumulationTime_Iio (t : Iio (0 : ℝ)) :
    IsLeftAccumulationTime (Iio (0 : ℝ)) t :=
  isLeftAccumulationTime_of_ordConnected ordConnected_Iio t
    ⟨⟨(t : ℝ) - 1, show (t : ℝ) - 1 < 0 by linarith [mem_Iio.1 t.2]⟩,
      show (t : ℝ) - 1 < t by linarith⟩

/-- **Non-vacuity of chart ball agreement (S6)**: on the shrinking round sphere, intrinsic at every
time, chart balls of the identity chart agree at every time, around every point, up to every
radius. -/
example (t : Iio (0 : ℝ)) (p : S2) (r : ℝ) : sphereChart.ChartBallsAgreeAt p t r :=
  sphereChart.chartBallsAgreeAt_of_isIntrinsicAt (isLeftAccumulationTime_Iio t)
    (isIntrinsic_evolving ordConnected_Iio _ _ _ t) p r

/-- **Non-vacuity of the bridge to the printed conclusion**: on the shrinking round sphere, at
every time `t < 0`, around every point and for every radius `ρ`,
`B_{g_t}(φ_t(p), ρ) = B(φ_t(p), ρ)`, and `d_{g_t}(φ_t(p), y) = d_t(φ_t(p), y)` on that ball
(`K = S²`). -/
example (t : Iio (0 : ℝ)) (p : S2) (ρ : ℝ) (y : sphereFlow.Slice t) :
    (sphereFlow.regularSliceEDist t (sphereChart.slice ⟨t, t.2⟩ p) y < ENNReal.ofReal ρ ↔
      edist (sphereChart.slice ⟨t, t.2⟩ p) y < ENNReal.ofReal ρ) ∧
    (edist (sphereChart.slice ⟨t, t.2⟩ p) y < ENNReal.ofReal ρ →
      sphereFlow.regularSliceEDist t (sphereChart.slice ⟨t, t.2⟩ p) y =
        edist (sphereChart.slice ⟨t, t.2⟩ p) y) :=
  have h := sphereChart.chartBallsAgreeAt_of_isIntrinsicAt (isLeftAccumulationTime_Iio t)
    (isIntrinsic_evolving ordConnected_Iio _ _ _ t) p ρ
  ⟨h.regularSliceEDist_lt_iff (mem_openTimes_sphereChart t) le_rfl
      (isCompact_univ : IsCompact (univ : Set S2)) (subset_univ _) y,
    fun hy => h.regularSliceEDist_eq_edist (mem_openTimes_sphereChart t) le_rfl
      (isCompact_univ : IsCompact (univ : Set S2)) (subset_univ _) hy⟩

/-- **Non-vacuity of ball agreement at one time (S0)**: on the shrinking round sphere the
assertion of Proposition 9.17(c) holds at every time, and hence, through
`regularBallsAgree_iff_forall_regularBallsAgreeAt`, at all times together. -/
example : sphereFlow.RegularBallsAgree :=
  regularBallsAgree_iff_forall_regularBallsAgreeAt.2 fun t =>
    regularBallsAgreeAt_of_isIntrinsicAt (isLeftAccumulationTime_Iio t)
      (isIntrinsic_evolving ordConnected_Iio _ _ _ t)

/-- **Non-vacuity of the chart intrinsic step (S6)**: on the shrinking round sphere, which is
compact, the hypotheses of `exists_slice_eq_riemannianEDistOf_eq_of_isIntrinsicAt` hold for every
point `y` of every slice, with `K = S²` and any radius `ρ > d_t(φ_t(p), y)`. -/
example (t : Iio (0 : ℝ)) (p : S2) (y : sphereFlow.Slice t) :
    ∃ q : S2, sphereChart.slice ⟨t, t.2⟩ q = y ∧
      riemannianEDistOf (I := 𝓡 sphereChart.dim) (sphereChart.metric t) p q =
        edist (sphereChart.slice ⟨t, t.2⟩ p) y := by
  have hy : edist (sphereChart.slice ⟨t, t.2⟩ p) y <
      ENNReal.ofReal ((edist (sphereChart.slice ⟨t, t.2⟩ p) y).toReal + 1) := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt (edist_ne_top _ _)]
    linarith
  exact sphereChart.exists_slice_eq_riemannianEDistOf_eq_of_isIntrinsicAt t.2
    (isLeftAccumulationTime_Iio t) (isIntrinsic_evolving ordConnected_Iio _ _ _ t)
    (isCompact_univ : IsCompact (univ : Set S2)) (subset_univ _) hy

/-- **Non-vacuity of the chart localization of `H`-centers (S5(i))**: on the shrinking round
sphere, which is `H₂`-concentrated, every point `φ_t(p)` has `H`-centers at the times
`t - 1/(n + 1)`, and they eventually lie in the chart image of any neighbourhood of `p`. -/
example (t : Iio (0 : ℝ)) (p : S2) {U : Set S2} (hU : U ∈ 𝓝 p) :
    ∃ (s : ℕ → Iio (0 : ℝ)) (hs : ∀ n, s n ≤ t) (z : ∀ n, sphereFlow.Slice (s n)),
      (∀ n, sphereFlow.IsHCenter (bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))
        (s n) t (hs n) (sphereChart.slice ⟨t, t.2⟩ p) (z n)) ∧
      ∀ᶠ n in atTop, ∃ (hn : (s n : ℝ) ∈ sphereChart.times) (q : S2), q ∈ U ∧
        sphereChart.slice ⟨s n, hn⟩ q = z n := by
  have ht0 : (t : ℝ) < 0 := t.2
  let s : ℕ → Iio (0 : ℝ) := fun n =>
    ⟨(t : ℝ) - 1 / ((n : ℝ) + 1), show (t : ℝ) - 1 / ((n : ℝ) + 1) < 0 by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith⟩
  have hs : ∀ n, s n ≤ t := fun n => show (t : ℝ) - 1 / ((n : ℝ) + 1) ≤ t by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hlim : Tendsto (fun n : ℕ => (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose z hz using fun n => sphereFlow.exists_isHCenter isHConcentrated_sphereFlow (s n) t
    (hs n) (sphereChart.slice ⟨t, t.2⟩ p)
  exact ⟨s, hs, z, hz, sphereChart.eventually_exists_slice_eq_of_isHCenter t.2 hU hs hlim hz⟩

end Sphere

end Bamler.MetricFlow

end

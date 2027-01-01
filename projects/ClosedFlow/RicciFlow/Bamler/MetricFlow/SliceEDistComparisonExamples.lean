/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SliceEDistComparison
import RicciFlow.Bamler.MetricFlow.SliceMeasurableIntegral
import RicciFlow.Bamler.MetricFlow.SliceManifoldBridgeExamples

/-!
# Checks of the single-time distance comparisons and of the σ-compact integral transfer

Companion of `SliceEDistComparison` (lane FB-6) and `SliceMeasurableIntegral` (lane FB-8).

- **Shrinking round sphere** (`sphereFlow`, IC-46). On the `2`-dimensional slice manifold at a time
  `t < 0`, the chain distance `sliceEDist` of the regular-part spacetime, the distance of the slice
  metric and the round distance `d_{g(t)}` of the sphere agree at the points of the identity chart
  (`sliceEDist_sphereFlow`). At every point `x` and radius `A > 0`, the open set
  `U = sliceBallOpens .. 2 x A` with the restricted slice metric carries the `cover` and
  `isCompact_closure` data of `IsChartOver` at the time of `x` (every neighbourhood is
  unscathed). The transported chart functions are Borel at every time.
- **Isolated-time flow** (`isolatedTimeFlow`, the single time `0`, not a left-accumulation time of
  `{0}`). Transported chart functions are Borel at the time `0`, a case outside
  `RegularChart.measurable_sliceData`.
- **Abstract consumers** on an arbitrary metric flow, one for each headline: direction (b) along a
  chain through two charts (no cheap metric flow with two charts is available: R-FB2A1's
  `TwoChart` is a Ricci flow spacetime, not a metric flow), the equality and `d_t ≤ sliceEDist`,
  the slice-ball package for FB-6 at an unscathed point, `toSlice_eq_iff`, and the integral
  transfer for FB-8.
-/

open Set Filter Topology Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow.SliceEDistComparisonExamples

universe u

section Sphere

open Bamler.SmoothFlow Bamler.SmoothFlow.ShrinkingRoundSphere

/-- **The three distances agree on the shrinking round sphere**: at a time `t < 0`, for points
`a, b` of the sphere, read in the `2`-dimensional slice manifold through the identity chart, the
chain distance of the regular-part spacetime equals the distance of the slice metric, which equals
the round distance `d_{g(t)}(a, b)`. The upper bound for the slice metric is the `1`-Lipschitz
slice map; the lower bound is `d_t ≤ d_{g_t}` with `d_t = d_{g(t)}` on the sphere. -/
theorem sliceEDist_sphereFlow (t : Iio (0 : ℝ)) (a b : S2) :
    (sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero
        compatible_sphereFlow).sliceEDist t
        (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl a :
          sphereFlow.regularPart)
        (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl b) =
      riemannianEDistOf (SliceManifold.metric sphereFlow t 2)
        (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl a)
        (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl b) ∧
    riemannianEDistOf (SliceManifold.metric sphereFlow t 2)
        (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl a)
        (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl b) =
      riemannianEDistOf (I := 𝓡 2) (flow t) a b := by
  refine ⟨SliceManifold.sliceEDist_eq_riemannianEDistOf ordConnected_Iio nontrivial_Iio_zero
    compatible_sphereFlow _ _, le_antisymm ?_ ?_⟩
  · exact sphereChart.riemannianEDistOf_sliceMetric_le (mem_openTimes_sphereChart t) rfl a b
  · have h := SliceManifold.edist_toSlice_le_riemannianEDistOf t.2
      (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl a)
      (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl b)
    -- `toSlice` of `ι(a)` is `a` by definition (`toSlice_toSliceManifold`)
    exact (regularSliceEDist_sphereFlow t a b).2.symm.trans_le h

/-- **The slice-ball data of FB-6 on the shrinking round sphere**: for every point `x`, radius
`A > 0`, window `T^±` and radius `a < A`, the centre over `x` lies in `U = sliceBallOpens .. 2 x A`;
every point of the slice ball `B(x, A)` is a point of `U` at restricted distance `< A` from the
centre (the `cover` field read in `U`); and the restricted ball of radius `a` has compact closure
in `U` (the `isCompact_closure` field read in `U`). -/
example (x : sphereFlow.regularPart) {A : ℝ} (hA : 0 < A) (Tm Tp : ℝ) {a : ℝ} (ha : a < A) :
    ∃ p : SliceManifold.sliceBallOpens ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow
        2 x A,
      ((p : SliceManifold sphereFlow ((x : sphereFlow.SpaceTime).time : ℝ) 2) :
          sphereFlow.regularPart) = x ∧
      (∀ z ∈ (sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero
          compatible_sphereFlow).sliceBall x A,
        ∃ w ∈ riemannianBallOf ((SliceManifold.metric sphereFlow
            ((x : sphereFlow.SpaceTime).time : ℝ) 2).restrictOpen
            (SliceManifold.sliceBallOpens ordConnected_Iio nontrivial_Iio_zero
              compatible_sphereFlow 2 x A)) p A,
          ((w : SliceManifold sphereFlow ((x : sphereFlow.SpaceTime).time : ℝ) 2) :
            sphereFlow.regularPart) = z) ∧
      IsCompact (closure (riemannianBallOf ((SliceManifold.metric sphereFlow
          ((x : sphereFlow.SpaceTime).time : ℝ) 2).restrictOpen
          (SliceManifold.sliceBallOpens ordConnected_Iio nontrivial_Iio_zero
            compatible_sphereFlow 2 x A)) p a)) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : SliceManifold sphereFlow ((x : sphereFlow.SpaceTime).time : ℝ) 2,
      (x₀ : sphereFlow.regularPart) = x :=
    SliceManifold.exists_val_eq_of_toSpaceTime_eq x sphereChart
      (isChartOver_sphereChart x A 0 0).time_mem (isChartOver_sphereChart x A 0 0).apply_eq
  have hmem := SliceManifold.mem_sliceBallOpens_self ordConnected_Iio nontrivial_Iio_zero
    compatible_sphereFlow hx₀ hA
  exact ⟨⟨x₀, hmem⟩, hx₀,
    SliceManifold.exists_mem_riemannianBallOf_restrictOpen_sliceBallOpens ordConnected_Iio
      nontrivial_Iio_zero compatible_sphereFlow hx₀ ⟨x₀, hmem⟩ rfl,
    SliceManifold.isCompact_closure_riemannianBallOf_restrictOpen_sliceBallOpens ordConnected_Iio
      nontrivial_Iio_zero compatible_sphereFlow hx₀ (isUnscathed_sphereFlow x A Tm Tp)
      ⟨x₀, hmem⟩ rfl ha⟩

/-- **The slice ball is the slice-metric ball on the shrinking round sphere**, for a point of the
identity chart. -/
example (t : Iio (0 : ℝ)) (a : S2) (A : ℝ) :
    (SliceManifold.val ⁻¹' (sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero
        compatible_sphereFlow).sliceBall
        (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl a) A :
        Set (SliceManifold sphereFlow t 2)) =
      riemannianBallOf (SliceManifold.metric sphereFlow t 2)
        (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl a) A :=
  SliceManifold.preimage_sliceBall_eq_riemannianBallOf ordConnected_Iio nontrivial_Iio_zero
    compatible_sphereFlow
    (x := sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl a) _ rfl A

/-- `toSlice_eq_iff` on the shrinking round sphere: the slice point of `ι(a)` is `a`. -/
example (t : Iio (0 : ℝ)) (a : S2) :
    SliceManifold.toSlice t.2
      (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl a) = a :=
  (SliceManifold.toSlice_eq_iff (F := sphereFlow) t.2 _ a).2 rfl

attribute [local instance] borelOf in
/-- **FB-8 on the shrinking round sphere**: transported chart functions are Borel at every time
`t < 0`. -/
example (t : Iio (0 : ℝ)) {f : S2 → ℝ} (hf : Continuous f) :
    Measurable (sphereChart.sliceData t.2 f) :=
  sphereChart.measurable_sliceData_of_sigmaCompact t.2 hf

end Sphere

section IsolatedTime

attribute [local instance] borelOf in
/-- **FB-8 at a time that is not a left-accumulation time**: on the isolated-time flow, the
transport of a continuous chart function by the chart `isolatedTimeChart a` at the time `0` is
Borel, although `0` is not a left-accumulation time of `{0}` (so
`RegularChart.measurable_sliceData` does not apply). -/
example (a : ℝ) {f : EuclideanSpace ℝ (Fin 0) → ℝ} (hf : Continuous f) :
    ¬ IsLeftAccumulationTime ({0} : Set ℝ) 0 ∧
      Measurable ((isolatedTimeChart a).sliceData (mem_singleton (0 : ℝ)) f) :=
  ⟨not_isLeftAccumulationTime_singleton 0,
    (isolatedTimeChart a).measurable_sliceData_of_sigmaCompact (mem_singleton 0) hf⟩

end IsolatedTime

section Abstract

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

include hI hIn hcompat in
/-- **Direction (b) along a chain through two charts**: if the slice maps of two admissible charts
`φ, ψ` meet, `ι_φ(b) = ι_ψ(c)`, then the chain `ι_φ(a), ι_φ(b), ι_ψ(d)` bounds the distance of the
slice metric: `d_{g_t}(ι_φ a, ι_ψ d) ≤ d_{g'_{φ,t}}(a, b) + d_{g'_{ψ,t}}(c, d)`. -/
example (φ ψ : F.RegularChart) (htφ : t ∈ φ.openTimes) (htψ : t ∈ ψ.openTimes)
    (hφ : φ.dim = n) (hψ : ψ.dim = n) (a b : φ.Carrier) (c d : ψ.Carrier)
    (hbc : φ.toSliceManifold htφ hφ b = ψ.toSliceManifold htψ hψ c) :
    riemannianEDistOf (SliceManifold.metric F t n) (φ.toSliceManifold htφ hφ a)
        (ψ.toSliceManifold htψ hψ d) ≤
      riemannianEDistOf (φ.metric t) a b + riemannianEDistOf (ψ.metric t) c d := by
  refine (SliceManifold.riemannianEDistOf_le_chainEDist hI hIn hcompat _
    [(φ.toSliceManifold htφ hφ b : F.regularPart)] _).trans (add_le_add ?_ ?_)
  · exact (F.regularPartSpacetime hI hIn hcompat).chartSliceEDist_le (φ := φ.toRegularPartChart)
      ⟨φ, rfl⟩ a b ⟨t, htφ⟩ rfl
  · change (F.regularPartSpacetime hI hIn hcompat).chartSliceEDist t
      (φ.toSliceManifold htφ hφ b : F.regularPart) (ψ.toSliceManifold htψ hψ d) ≤ _
    rw [hbc]
    exact (F.regularPartSpacetime hI hIn hcompat).chartSliceEDist_le (φ := ψ.toRegularPartChart)
      ⟨ψ, rfl⟩ c d ⟨t, htψ⟩ rfl

include hI hIn hcompat in
/-- **The equality and `d_t`**: on the slice manifold, `d_t ≤ d_{g_t} = 𝓢.sliceEDist t`. -/
example (ht : t ∈ I) (z w : SliceManifold F t n) :
    edist (SliceManifold.toSlice ht z) (SliceManifold.toSlice ht w) ≤
      (F.regularPartSpacetime hI hIn hcompat).sliceEDist t (z : F.regularPart) w :=
  (SliceManifold.edist_toSlice_le_riemannianEDistOf ht z w).trans_eq
    (SliceManifold.sliceEDist_eq_riemannianEDistOf hI hIn hcompat z w).symm

include hI hIn hcompat in
/-- **The slice-ball package for FB-6 at an unscathed point**: if `P(x; A, -T⁻, T⁺)` is unscathed
and `A > 0`, then in the dimension `n` of a regular chart through `x`, the open set
`U = sliceBallOpens hI hIn hcompat n x A` of the slice manifold at the time of `x`, with the
restricted slice metric and the centre over `x`, satisfies the `cover` and `isCompact_closure`
conditions of `IsChartOver` at that time. -/
example (x : F.regularPart) {A Tm Tp : ℝ} (hA : 0 < A)
    (h : (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x A Tm Tp) :
    ∃ (m : ℕ) (p : SliceManifold.sliceBallOpens hI hIn hcompat m x A),
      ((p : SliceManifold F ((x : F.SpaceTime).time : ℝ) m) : F.regularPart) = x ∧
      (∀ z ∈ (F.regularPartSpacetime hI hIn hcompat).sliceBall x A,
        ∃ w ∈ riemannianBallOf ((SliceManifold.metric F ((x : F.SpaceTime).time : ℝ) m).restrictOpen
            (SliceManifold.sliceBallOpens hI hIn hcompat m x A)) p A,
          ((w : SliceManifold F ((x : F.SpaceTime).time : ℝ) m) : F.regularPart) = z) ∧
      ∀ a < A, IsCompact (closure (riemannianBallOf
        ((SliceManifold.metric F ((x : F.SpaceTime).time : ℝ) m).restrictOpen
          (SliceManifold.sliceBallOpens hI hIn hcompat m x A)) p a)) := by
  obtain ⟨m, x₀, hx₀⟩ := SliceManifold.exists_val_eq x
  have hmem := SliceManifold.mem_sliceBallOpens_self hI hIn hcompat hx₀ hA
  exact ⟨m, ⟨x₀, hmem⟩, hx₀,
    SliceManifold.exists_mem_riemannianBallOf_restrictOpen_sliceBallOpens hI hIn hcompat hx₀
      ⟨x₀, hmem⟩ rfl,
    fun a ha => SliceManifold.isCompact_closure_riemannianBallOf_restrictOpen_sliceBallOpens hI
      hIn hcompat hx₀ h ⟨x₀, hmem⟩ rfl ha⟩

/-- **`toSlice_eq_iff`, abstract**: the slice point of `ι_φ(a)` is the chart slice point
`φ_t(a)`. -/
example (ht : t ∈ I) (φ : F.RegularChart) (htφ : t ∈ φ.openTimes) (hn : φ.dim = n)
    (a : φ.Carrier) :
    SliceManifold.toSlice ht (φ.toSliceManifold htφ hn a) = φ.slice ⟨t, htφ.1⟩ a :=
  (SliceManifold.toSlice_eq_iff ht _ _).2 rfl

section Measurable

attribute [local instance] borelOf

/-- **The integral transfer for FB-8 at every chart time, abstract**: if `φ_t^* ν = v dg'_t` with
`v ≥ 0` Borel, the transport of a continuous `u ≥ 0` integrates against `ν` to `∫ v u dg'_t`, and
the integral of `ν` over a Borel function supported in the chart image is read in the chart. -/
example (φ : F.RegularChart) (ht : t ∈ φ.times) {ν : Measure (F.Slice ⟨t, φ.times_subset ht⟩)}
    {v : φ.Carrier → ℝ} (hv : Measurable v) (hv0 : ∀ a, 0 ≤ v a)
    (hν : Measure.comap (φ.slice ⟨t, ht⟩) ν =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity
        fun a => ENNReal.ofReal (v a))
    {f : φ.Carrier → ℝ} (hf : Continuous f) (hf0 : ∀ a, 0 ≤ f a) :
    ∫ y, φ.sliceData ht f y ∂ν =
        ∫ a, v a * f a ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) ∧
      ∫ y, φ.sliceData ht f y ∂ν =
        ∫ a, v a * φ.sliceData ht f (φ.slice ⟨t, ht⟩ a)
          ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) := by
  have hnn : ∀ y, 0 ≤ φ.sliceData ht f y := fun y => by
    unfold RegularChart.sliceData
    split_ifs
    · exact hf0 _
    · exact le_rfl
  exact ⟨RegularChart.integral_sliceData_of_sigmaCompact ht hv hv0 hν hf hf0,
    RegularChart.integral_eq_integral_slice_of_sigmaCompact ht hv hv0 hν
      (φ.measurable_sliceData_of_sigmaCompact ht hf) hnn
      fun y hy => by rw [RegularChart.sliceData, dite_eq_right hy]⟩

end Measurable

end Abstract

end Bamler.MetricFlow.SliceEDistComparisonExamples

end

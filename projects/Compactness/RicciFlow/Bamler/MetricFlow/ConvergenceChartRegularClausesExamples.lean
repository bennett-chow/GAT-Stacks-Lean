/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceZeroDimExamples
import RicciFlow.Bamler.MetricFlow.ChartRealizationExamples
import RicciFlow.Bamler.MetricFlow.RegularChartBarrierExamples

/-!
# One chart's bounds give the clauses of Definition 9.20: examples

Non-vacuity of `ConvergenceChartRegularClauses` (lane G2 of scout S-DOM's route A′ to the domain
clause of Theorem 9.21; Bamler, *Compactness theory of the space of super Ricci flows*,
Inventiones 2023, Definition 9.20).

- **G2 in dimension `0`** (`pointPair_regularClauses`, `volume_zero_ofReal_pos`). For the
  constant one-point sequence `pointPair` (whose standing assumptions `pointPair_setting` give the
  compatibility of regular parts) and its `0`-dimensional regular chart `onePointChart`, the chart
  flow at `(0, 0)` has the bounds of Definition 9.20 at scale `1` with volume `vol(ℝ⁰) > 0`
  (`ZeroDimExamples.pointFlow_bounds`), so `regularClauses_of_bounds` gives Definition 9.20's
  clauses at scale `1/2`, with `|B(x, 1/2)| ≥ vol(ℝ⁰)`. No dimension hypothesis is used.
- **Capture, volume and curvature naturality in dimension `2`** (`sphere_sliceBall_subset_image`,
  `sphere_volume_le_sliceVolume`, `sphere_rmBoundedOn_curvDerivNorm`). On the shrinking round
  2-sphere `sphereFlow` with its identity chart `sphereChart`, the slice ball of radius `ρ/2` of
  `R` lies in the chart image of the chart ball of radius `ρ`, the chart ball volume is at most the
  slice volume of the slice ball, and the curvature read in `sphereChart` bounds the curvature read
  in every chart of the atlas of `R` at the same point.
- **G2 in full in dimension `2`** (`sphere_bounds`, `sphere_regularClauses`; review R-G2, F1 and
  A6, from the reviewer's consumer). At time `-1` the sphere chart has `ChartFlow.Bounds ρ α` with
  the window `[-1 - ρ², -1 + ρ²]` in the open chart times. This uses only public lemmas:
  `sphereChart_exists_scale_curvDerivNorm_le` (`RegularChartBarrierExamples`),
  `isRicciFlowOn_flow`, the compactness of `S²`, and the open positivity and local finiteness of
  the volume measure. The single-flow G2 lemmas then give every clause of Definition 9.20 at scale
  `ρ/2`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.RegularClausesExamples

/-- `ℝ⁰`, the model of the `0`-dimensional example. -/
local notation "ℝ⁰" => EuclideanSpace ℝ (Fin 0)

open Lemma923Map.Examples ZeroDimExamples in
/-- **G2 on the one-point sequence** (Definition 9.20, lane G2, scout S-DOM): at the point
`x = φ(0, 0)` of the `0`-dimensional chart `onePointChart` of the constant one-point sequence, `x`
is regular, `P(x; 1/2)` is unscathed, `|Rm| ≤ (1/2)⁻²` on it, and `|B(x, 1/2)| ≥ vol(ℝ⁰)`. -/
theorem pointPair_regularClauses :
    onePointChart.toSpaceTime ((0 : ℝ⁰), ⟨0, mem_univ 0⟩) ∈ pointPair.flow.regularPart ∧
      RegularUnscathed (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
        (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' none
        (onePointChart.toSpaceTime ((0 : ℝ⁰), ⟨0, mem_univ 0⟩)) (1 / 2) ∧
      RegularCurvatureBound (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
        (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' none
        (onePointChart.toSpaceTime ((0 : ℝ⁰), ⟨0, mem_univ 0⟩)) (1 / 2) ∧
      ENNReal.ofReal ((riemannianVolumeMeasure (𝓡 0) ℝ⁰ euclideanMetric) univ).toReal ≤
        regularBallVolume (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
          (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' none
          (onePointChart.toSpaceTime ((0 : ℝ⁰), ⟨0, mem_univ 0⟩)) (1 / 2) :=
  regularClauses_of_bounds (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
    (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' (o := none)
    onePointChart (0 : ℝ⁰) (mem_univ 0) one_pos pointFlow_bounds fun _ _ => ⟨mem_univ _, univ_mem⟩

/-- The volume of the point `ℝ⁰` is positive, so the volume clause of Definition 9.20 in
`pointPair_regularClauses` is not vacuous (lane G2, scout S-DOM). -/
theorem volume_zero_ofReal_pos :
    0 < ENNReal.ofReal ((riemannianVolumeMeasure (𝓡 0) ℝ⁰ euclideanMetric) univ).toReal :=
  ENNReal.ofReal_pos.2 ZeroDimExamples.volume_zero_pos

open Bamler.SmoothFlow.ShrinkingRoundSphere

/-- The Ricci flow spacetime `R` of the regular part of `sphereFlow`, in this file. -/
local notation "𝓡ₛ" =>
  sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow

/-- **Capture on the 2-sphere** (Definition 9.20, lane G2, scout S-DOM): at every time `s < 0`,
every point `a` and every radius `ρ > 0`, the slice ball `B(φ(a, s), ρ/2)` of `R` lies in
`φ(B_{g_s}(a, ρ) × {s})` (the closure of the chart ball is compact because the sphere is). -/
theorem sphere_sliceBall_subset_image {s : ℝ} (hs : s < 0) (a : sphereChart.Carrier) {ρ : ℝ}
    (hρ : 0 < ρ) :
    (𝓡ₛ).sliceBall (sphereChart.toRegularPartChart (a, ⟨s, mem_openTimes_sphereChart ⟨s, hs⟩⟩))
        (ρ / 2) ⊆
      (fun y : sphereChart.Carrier =>
          sphereChart.toRegularPartChart (y, ⟨s, mem_openTimes_sphereChart ⟨s, hs⟩⟩)) ''
        riemannianBallOf (sphereChart.metric s) a ρ := by
  have : CompactSpace sphereChart.Carrier := inferInstanceAs (CompactSpace S2)
  exact sphereChart.sliceBall_subset_image_riemannianBallOf ordConnected_Iio nontrivial_Iio_zero
    compatible_sphereFlow a (mem_openTimes_sphereChart ⟨s, hs⟩) hρ isClosed_closure.isCompact

/-- **Volume on the 2-sphere** (Definition 9.20, lane G2, scout S-DOM): the chart ball volume is
at most the slice volume of the slice ball of `R` of the same radius. -/
theorem sphere_volume_le_sliceVolume {s : ℝ} (hs : s < 0) (a : sphereChart.Carrier) (r : ℝ) :
    riemannianVolumeMeasure (𝓡 sphereChart.dim) sphereChart.Carrier (sphereChart.metric s)
        (riemannianBallOf (sphereChart.metric s) a r) ≤
      (𝓡ₛ).sliceVolume s ((𝓡ₛ).sliceBall
        (sphereChart.toRegularPartChart (a, ⟨s, mem_openTimes_sphereChart ⟨s, hs⟩⟩)) r) :=
  sphereChart.volume_riemannianBallOf_le_sliceVolume ordConnected_Iio nontrivial_Iio_zero
    compatible_sphereFlow a (mem_openTimes_sphereChart ⟨s, hs⟩) r

/-- **Curvature naturality on the 2-sphere** (Definition 9.20, lane G2, scout S-DOM): at the point
`φ(a, s)` of the regular part, the curvature read in `sphereChart` bounds `|Rm|` read in every
chart of the atlas of `R`. -/
theorem sphere_rmBoundedOn_curvDerivNorm {s : ℝ} (hs : s < 0) (a : sphereChart.Carrier) :
    (𝓡ₛ).RmBoundedOn {⟨sphereChart.toSpaceTime (a, ⟨s, hs⟩),
        sphereChart.isRegularPoint (a, ⟨s, hs⟩) (mem_openTimes_sphereChart ⟨s, hs⟩).2⟩}
      (curvDerivNorm 0 (sphereChart.metric s) a) :=
  sphereChart.rmBoundedOn_of_curvDerivNorm_le ordConnected_Iio nontrivial_Iio_zero
    compatible_sphereFlow _ fun _ hy => ⟨(a, ⟨s, hs⟩), mem_openTimes_sphereChart ⟨s, hs⟩,
      congrArg Subtype.val hy.symm, le_rfl⟩

/-- `-1` is a relatively interior time of the identity chart of the shrinking round
2-sphere (review R-G2, A6). -/
theorem mem_openTimes_neg_one : (-1 : ℝ) ∈ sphereChart.openTimes :=
  mem_openTimes_sphereChart ⟨-1, show (-1 : ℝ) < 0 by norm_num⟩

/-- **The bounds of Definition 9.20 on the round sphere** (lane G2, scout S-DOM; review R-G2, F1
and A6): at `s = -1`, some scale `ρ > 0` and volume `α > 0` with `Bounds ρ α` at every point and
the window in the open chart times, from public lemmas only. -/
theorem sphere_bounds (a : sphereChart.Carrier) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ α : ℝ, 0 < α ∧ (sphereChart.toChartFlow a (-1)).Bounds ρ α ∧
      Icc ((-1 : ℝ) - ρ ^ 2) (-1 + ρ ^ 2) ⊆ sphereChart.openTimes := by
  obtain ⟨ρ₀, hρ₀, hcurv⟩ := sphereChart_exists_scale_curvDerivNorm_le (t₁ := -2) (t₂ := -1 / 2)
    (by norm_num) (by norm_num)
  have hρ : 0 < min ρ₀ (1 / 2) := lt_min hρ₀ (by norm_num)
  have hρle : min ρ₀ (1 / 2) ≤ ρ₀ := min_le_left _ _
  have hρh : min ρ₀ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  set ρ := min ρ₀ (1 / 2)
  have hρ2 : ρ ^ 2 ≤ 1 / 4 := by nlinarith
  have : CompactSpace sphereChart.Carrier := inferInstanceAs (CompactSpace S2)
  have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 sphereChart.dim)
    (M := sphereChart.Carrier) (sphereChart.metric (-1))
  have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓡 sphereChart.dim)
    (M := sphereChart.Carrier) (sphereChart.metric (-1))
  have hwin : ∀ s ∈ Icc ((-1 : ℝ) - ρ ^ 2) (-1 + ρ ^ 2), -2 ≤ s ∧ s ≤ -1 / 2 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hw : Icc ((-1 : ℝ) - ρ ^ 2) (-1 + ρ ^ 2) ⊆ sphereChart.openTimes := fun s hs =>
    mem_openTimes_sphereChart ⟨s, show s < 0 by linarith [(hwin s hs).2]⟩
  have hamem : a ∈ riemannianBallOf (sphereChart.metric (-1)) a (ρ / 2) := by
    change riemannianEDistOf (sphereChart.metric (-1)) a a < ENNReal.ofReal (ρ / 2)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (half_pos hρ)
  have hopen : IsOpen (riemannianBallOf (sphereChart.metric (-1)) a (ρ / 2)) :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist _ _) continuous_const
  have hpos : 0 < riemannianVolumeMeasure (𝓡 sphereChart.dim) sphereChart.Carrier
      (sphereChart.metric (-1)) (riemannianBallOf (sphereChart.metric (-1)) a (ρ / 2)) :=
    hopen.measure_pos _ ⟨a, hamem⟩
  have hfin : riemannianVolumeMeasure (𝓡 sphereChart.dim) sphereChart.Carrier
      (sphereChart.metric (-1)) (riemannianBallOf (sphereChart.metric (-1)) a (ρ / 2)) ≠ ⊤ :=
    ((measure_mono (subset_univ _)).trans_lt isCompact_univ.measure_lt_top).ne
  refine ⟨ρ, hρ, _, ENNReal.toReal_pos hpos.ne' hfin, ⟨?_, ?_, ?_, ENNReal.ofReal_toReal_le⟩, hw⟩
  · refine isRicciFlowOn_flow.mono fun s hs => ?_
    have hs' : s ∈ Icc ((-1 : ℝ) - ρ ^ 2) (-1 + ρ ^ 2) := hs
    change s < 0
    linarith [(hwin s hs').2]
  · change IsCompact (closure (riemannianBallOf (sphereChart.metric (-1)) a ρ))
    exact isClosed_closure.isCompact
  · have hself : ∀ w : sphereChart.Carrier,
        w ∈ {y | riemannianEDistOf (sphereChart.metric (-1 / 2)) w y < ENNReal.ofReal ρ₀} :=
      fun w => by
        change riemannianEDistOf (sphereChart.metric (-1 / 2)) w w < ENNReal.ofReal ρ₀
        rw [riemannianEDistOf_self]
        exact ENNReal.ofReal_pos.2 hρ₀
    intro s hs z _
    have hs' : s ∈ Icc ((-1 : ℝ) - ρ ^ 2) (-1 + ρ ^ 2) := hs
    have hsI : s ∈ uIcc (-1 / 2 : ℝ) (-1 / 2 + -(-1 / 2 - -2)) :=
      Set.mem_uIcc.2 (Or.inr ⟨by linarith [(hwin s hs').1], by linarith [(hwin s hs').2]⟩)
    have h1 := (hcurv z).2 (s, z) (Set.mk_mem_prod hsI (hself z))
    exact h1.trans (inv_anti₀ (pow_pos hρ 2) (pow_le_pow_left₀ hρ.le hρle 2))

/-- **G2 on the round sphere, every clause** (lane G2's single-flow lemmas, dimension 2; review
R-G2, A6): at
`x = φ(a, -1)`, `x` is regular, `P(x; ρ/2)` is unscathed in `R`, `|Rm| ≤ (ρ/2)⁻²` on it, and the
slice ball `B(x, ρ/2)` has volume at least `α > 0`. -/
theorem sphere_regularClauses (a : sphereChart.Carrier) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ α : ℝ, 0 < α ∧
      sphereChart.toSpaceTime (a, ⟨-1, mem_openTimes_neg_one.1⟩) ∈ sphereFlow.regularPart ∧
      (𝓡ₛ).IsUnscathed
        (sphereChart.toRegularPartChart (a, ⟨-1, mem_openTimes_neg_one⟩)) (ρ / 2)
        ((ρ / 2) ^ 2) ((ρ / 2) ^ 2) ∧
      (𝓡ₛ).RmBoundedOn ((𝓡ₛ).parabolicBall
        (sphereChart.toRegularPartChart (a, ⟨-1, mem_openTimes_neg_one⟩)) (ρ / 2))
        ((ρ / 2) ^ 2)⁻¹ ∧
      ENNReal.ofReal α ≤ (𝓡ₛ).sliceVolume (-1) ((𝓡ₛ).sliceBall
        (sphereChart.toRegularPartChart (a, ⟨-1, mem_openTimes_neg_one⟩)) (ρ / 2)) := by
  obtain ⟨ρ, hρ, α, hα, hb, hw⟩ := sphere_bounds a
  refine ⟨ρ, hρ, α, hα,
    sphereChart.isRegularPoint (a, ⟨-1, mem_openTimes_neg_one.1⟩) mem_openTimes_neg_one.2,
    sphereChart.isUnscathed_of_bounds ordConnected_Iio nontrivial_Iio_zero compatible_sphereFlow
      a mem_openTimes_neg_one hρ hb hw,
    sphereChart.rmBoundedOn_parabolicBall_of_bounds ordConnected_Iio nontrivial_Iio_zero
      compatible_sphereFlow a mem_openTimes_neg_one hρ hb hw, ?_⟩
  exact hb.volume.trans (sphereChart.volume_riemannianBallOf_le_sliceVolume ordConnected_Iio
    nontrivial_Iio_zero compatible_sphereFlow a mem_openTimes_neg_one (ρ / 2))

end Bamler.MetricFlow.SmoothConvergence.RegularClausesExamples

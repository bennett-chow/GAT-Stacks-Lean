/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceLocalLimit
import RicciFlow.Bamler.MetricFlow.RegularPartDimensionBoundUnconditional
import DifferentialGeometry.Geometry.Measure.LocalIsometryOn
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph

/-!
# Chart realization of unscathed parabolic neighbourhoods

`ChartRealizationK` (`SmoothConvergenceLocalLimit`, IC-32) realizes Definition 9.20 in regular
charts: for a witness of smooth convergence at `x_∞`, infinitely many `x_k` carry a regular chart
of one dimension `n` whose chart flow satisfies the bounds of Definition 9.20 at fixed `r, α > 0`.
Its proof has six steps (R-920 A3): (1) a chart realizing the unscathed ball, (2) its gluing into
one regular chart, (3) slice volume versus chart volume, (4) Bishop–Gromov from the witness
radius down to the half radius, (5) a frequently constant dimension, (6) a time window inside
`I^k`. This file proves (3)–(6) and isolates (1)–(2) as the per-flow statement
`UnscathedChartRealizationK`.

## Main definitions

- `RegularChart.IsChartOver`: a regular chart `ψ` over `P(x; A, -T⁻, T⁺)` of the regular part:
  `ψ(y, t(x)) = x`, the open window `(t - T⁻, t + T⁺) ∩ I` lies in the chart interval (a
  neighbourhood of `t(x)` in `I`), chart balls of radius `< A` have compact closure, and the
  chart ball of radius `A` covers the slice ball `B(x, A)` of the spacetime
  `R = regularPartSpacetime`.
- `UnscathedChartRealizationK` (status K): every unscathed `P(x; A, -T⁻, T⁺)`, `A > 0`, of a
  metric flow with compatible regular charts carries a chart over it. One flow, no sequence, no
  curvature, volume or dimension.
- `ChartRealization.ballVolumeConstant`: the volume constant of step (4).

## Main results

- `RicciFlowSpacetime.sliceVolume_le_of_subset_chartSliceImage` (step (3)): a subset of one atlas
  chart slice `φ(V × {t})` has slice volume at most `|V|_{g'_t}`, through the isometric
  transitions and DG's `riemannianVolumeMeasure_image_eq_of_injOn_local_isometry`.
- `RicciFlowSpacetime.chart_mem_parabolicNbhd`, `RegularChart.curvDerivNorm_le_of_rmBoundedOn`:
  chart cylinders lie in the parabolic neighbourhood, so `RmBoundedOn` passes to the chart.
- `ChartRealization.le_volume_ball_of_isCompact_closure` (step (4)): local Bishop–Gromov from
  radius `R` to `s < R` under `|Rm| ≤ R⁻²` on the open ball and compact closures below `R`.
- `RegularChart.IsChartOver.bounds`: the bounds of Definition 9.20 for one chart over `P(x; R)`.
- `SmoothConvergence.Setting.exists_eventually_Icc_subset_times` (step (6)).
- `SmoothConvergence.Witness.eventually_exists_chart_bounds_window`: steps (3), (4) and (6) for
  each large `k`, keeping the chart window `[t(x_k) - ρ², t(x_k) + ρ²]` in the relative interior of
  the chart interval.
- `SmoothConvergence.chartRealizationK_of_unscathedChartRealization`: the reduction, with step
  (5) from IC-38's `RegularChart.dim_le_floor_of_isHConcentrated` and a finite pigeonhole.
- `SmoothConvergence.Witness.exists_localFlowLimit_of_unscathedChartRealization`: the IC-32
  corollary modulo the reduced statement only.
- `RegularChart.IsChartOver.kernelSpeed`, `RegularChart.exists_kernelSpeedChart_of_unscathed`:
  the chart hypotheses of `RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt`
  (Lemma 9.19(a), R-AIR3 AD-2) at scale `r/2` from a chart over an unscathed backward
  neighbourhood with `|Rm| ≤ r⁻²`.
- `edist_le_sliceEDist_regularPartSpacetime`: `d_t ≤ d_{g_t}` on regular points.

## Why the reduced statement is true, and what is missing

Take `M' = B(x, A)` in the slice `R_t`, flowed along `∂_t` over the times `J`, the convex hull
of `(t - T⁻, t + T⁺) ∩ I` and `(t - ε, t + ε) ∩ I`, where `ε > 0` comes from the compactness of
the closure of `B(x, A)` in `R_t` (finitely many atlas charts cover it, each defined on a
relatively open interval around `t`). Then `J` is relatively open in `I`, and every point of
`B(x, A)` survives on `J`: on the window by unscathedness (survival up to a time is survival on
the whole segment from `t`), near `t` by the choice of `ε`. So the flow-box map
`Ψ : B(x, A) × J → R`, `(y', s) ↦ y'(s)`, is an open embedding (uniqueness of worldlines), the
pulled-back metrics are a Ricci flow by chart compatibility, and the heat and conjugate heat
conditions of Definition 9.11 are local, so they hold because they hold in every regular chart.
The window is open: a chart over the closed window `[t - T⁻, t + T⁺] ∩ I` would have to reach
strictly beyond each window end interior to `I` (chart intervals are relatively open and chart
images are open), a uniform survival margin that unscathedness does not give (R-CRK, RF-1).
Formalizing this needs a smooth structure on the slices `R_t` (from the restricted charts), the
flow-box embedding, the gluing of the local heat conditions, and constancy of the dimension on
the chain-connected slice ball; see `the project notes` in the blueprint.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `modelVolume_mono_of_nonpos` from private
`negative_modelVolume_mono_radius` in
`Geometry/Comparison/Volume/CompleteSupportMeetingMultiplicitySol.lean`. Changes: the curvature `K =
-1` is generalised to `K ≤ 0`.
-/

open Set Filter MeasureTheory Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace RicciFlow.Geometry.RicciFlowSpacetime

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] {𝓢 : RicciFlowSpacetime I 𝓜}

/-- **A chart point survives along its chart worldline**: if the segment between `t` and `s`
lies in the interval of an atlas chart `φ`, then `φ(z, t)` survives until `s` with
`φ(z, t)(s) = φ(z, s)`. -/
theorem survivesTo_chart {φ : SpacetimeChart I 𝓜 𝓢.time} (hφ : φ ∈ 𝓢.atlas) (z : φ.Carrier)
    {t s : ℝ} (ht : t ∈ φ.times) (hs : s ∈ φ.times) (hseg : uIcc t s ⊆ φ.times) :
    𝓢.SurvivesTo (φ (z, ⟨t, ht⟩)) s (φ (z, ⟨s, hs⟩)) := by
  classical
  have hx : 𝓢.time (φ (z, ⟨t, ht⟩)) = t := 𝓢.time_chart_apply _ _
  let γ : ℝ → 𝓜 := fun σ => if h : σ ∈ φ.times then φ (z, ⟨σ, h⟩) else φ (z, ⟨t, ht⟩)
  refine ⟨γ, ?_, ?_, ?_⟩
  · rw [hx]
    intro σ _
    refine ⟨φ, hφ, z, eventually_nhdsWithin_of_forall fun r hr => ⟨hseg hr, ?_⟩⟩
    simp only [γ, dite_eq_left (hseg hr)]
  · rw [hx]
    simp only [γ, dite_eq_left ht]
  · simp only [γ, dite_eq_left hs]

/-- **The chart cylinder lies in the parabolic neighbourhood.** For an atlas chart `φ`, chart
points `y, z` with `d_{g'_t}(y, z) < A` and a time `s ∈ [t - T⁻, t + T⁺]` such that the segment
between `t` and `s` lies in the chart interval, `φ(z, s) ∈ P(φ(y, t); A, -T⁻, T⁺)`. -/
theorem chart_mem_parabolicNbhd {φ : SpacetimeChart I 𝓜 𝓢.time} (hφ : φ ∈ 𝓢.atlas)
    (y z : φ.Carrier) {t s A Tm Tp : ℝ} (ht : t ∈ φ.times) (hs : s ∈ φ.times)
    (hseg : uIcc t s ⊆ φ.times) (hz : riemannianEDistOf (φ.metric t) y z < ENNReal.ofReal A)
    (hsw : s ∈ Icc (t - Tm) (t + Tp)) :
    φ (z, ⟨s, hs⟩) ∈ 𝓢.parabolicNbhd (φ (y, ⟨t, ht⟩)) A Tm Tp := by
  have hx : 𝓢.time (φ (y, ⟨t, ht⟩)) = t := 𝓢.time_chart_apply _ _
  rw [mem_parabolicNbhd]
  refine ⟨φ (z, ⟨t, ht⟩), ⟨by rw [hx, time_chart_apply], ?_⟩, s, by rw [hx]; exact hsw,
    survivesTo_chart hφ z ht hs hseg⟩
  rw [hx]
  exact (𝓢.sliceEDist_le hφ y z ⟨t, ht⟩ rfl).trans_lt hz

attribute [local instance] borelOf

/-- **The transition into one atlas chart is a volume-preserving open embedding on every chart
piece it covers.** Let `θ, φ` be atlas charts defined at `t`, `U` an open set of `θ`-points whose
time-`t` image lies in `φ(V × {t})`, and `f : M'_θ → M'_φ` a map with `φ(f z, t) = θ(z, t)` on
`U`. Then `f` is injective on `U`, `f(U) ⊆ V` is open, and `|U|_{g'_{θ,t}} = |f(U)|_{g'_{φ,t}}`
(the transition is locally the compatibility map, a smooth isometric local diffeomorphism). -/
theorem volume_eq_image_of_chartSliceImage_subset {θ φ : SpacetimeChart I 𝓜 𝓢.time}
    (hθ : θ ∈ 𝓢.atlas) (hφ : φ ∈ 𝓢.atlas) {t : ℝ} (htθ : t ∈ θ.times) (htφ : t ∈ φ.times)
    {U : Set θ.Carrier} (hU : IsOpen U) {V : Set φ.Carrier}
    (hUV : 𝓢.chartSliceImage θ t U ⊆ 𝓢.chartSliceImage φ t V) (f : θ.Carrier → φ.Carrier)
    (hf : ∀ z ∈ U, φ (f z, ⟨t, htφ⟩) = θ (z, ⟨t, htθ⟩)) :
    InjOn f U ∧ f '' U ⊆ V ∧ IsOpen (f '' U) ∧
      riemannianVolumeMeasure (𝓡 θ.dim) θ.Carrier (θ.metric t) U =
        riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) (f '' U) := by
  have htI : t ∈ I := θ.times_subset htθ
  have hinj : InjOn f U := fun z hz z' hz' h => by
    have h' : θ (z, ⟨t, htθ⟩) = θ (z', ⟨t, htθ⟩) := by rw [← hf z hz, ← hf z' hz', h]
    exact congrArg Prod.fst (θ.injective h')
  have hV : f '' U ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hwV, htw, hw⟩ := hUV ⟨z, hz, htθ, rfl⟩
    have h' : φ (w, ⟨t, htφ⟩) = φ (f z, ⟨t, htφ⟩) := hw.trans (hf z hz).symm
    obtain rfl : w = f z := congrArg Prod.fst (φ.injective h')
    exact hwV
  -- near every point of `U`, `f` is the compatibility transition
  have hloc : ∀ z ∈ U, ∃ χ : θ.Carrier → φ.Carrier, f =ᶠ[𝓝 z] χ ∧
      IsLocalDiffeomorphAt (𝓡 θ.dim) (𝓡 φ.dim) ∞ χ z ∧ χ z = f z ∧
      ∀ v w : TangentSpace (𝓡 θ.dim) z,
        (φ.metric t).inner (χ z) (mfderiv (𝓡 θ.dim) (𝓡 φ.dim) χ z v)
          (mfderiv (𝓡 θ.dim) (𝓡 φ.dim) χ z w) = (θ.metric t).inner z v w := by
    intro z hz
    obtain ⟨χ, W, Jt, hWo, hzW, hχz, hJ, hJθ, hJφ, hχd, hχm, hχe⟩ :=
      𝓢.compatible θ hθ φ hφ (z, ⟨t, htθ⟩) (f z, ⟨t, htφ⟩) (hf z hz).symm
    have htJ : t ∈ Jt := mem_of_mem_nhdsWithin htI hJ
    refine ⟨χ, ?_, hχd ⟨z, hzW⟩, hχz, fun v w => hχm t htJ z hzW v w⟩
    filter_upwards [hWo.mem_nhds hzW, hU.mem_nhds hz] with y hyW hyU
    have h' : φ (f y, ⟨t, htφ⟩) = φ (χ y, ⟨t, htφ⟩) :=
      (hf y hyU).trans (hχe y hyW t htθ htφ htJ)
    exact congrArg Prod.fst (φ.injective h')
  have hdiff : IsLocalDiffeomorphOn (𝓡 θ.dim) (𝓡 φ.dim) ∞ f U := fun z => by
    obtain ⟨χ, hfχ, hχd, -, -⟩ := hloc z z.2
    exact IsLocalDiffeomorphAt.of_eventuallyEq hfχ hχd
  have hmetric : ∀ z ∈ U, ∀ v w : TangentSpace (𝓡 θ.dim) z,
      (θ.metric t).inner z v w = (φ.metric t).inner (f z) (mfderiv (𝓡 θ.dim) (𝓡 φ.dim) f z v)
        (mfderiv (𝓡 θ.dim) (𝓡 φ.dim) f z w) := by
    intro z hz v w
    obtain ⟨χ, hfχ, -, hχz, hχm⟩ := hloc z hz
    have hd : ∀ v, mfderiv (𝓡 θ.dim) (𝓡 φ.dim) f z v = mfderiv (𝓡 θ.dim) (𝓡 φ.dim) χ z v :=
      fun v => by rw [hfχ.mfderiv_eq]; rfl
    rw [hd v, hd w, ← hχz]
    exact (hχm v w).symm
  have hopen : IsOpen (f '' U) := by
    have h := (isLocalDiffeomorph_restrict_open ⟨U, hU⟩ hdiff).isOpenMap.isOpen_range
    convert h using 1
    ext w
    exact ⟨fun ⟨z, hz, hzw⟩ => ⟨⟨z, hz⟩, hzw⟩, fun ⟨z, hzw⟩ => ⟨z, z.2, hzw⟩⟩
  have := borelSpace_borelOf θ.Carrier
  exact ⟨hinj, hV, hopen,
    Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injOn_local_isometry (θ.metric t)
      (φ.metric t) f ⟨U, hU⟩ hdiff hinj hmetric hU.measurableSet subset_rfl⟩

/-- **Slice volume versus chart volume** (step (3) of `ChartRealizationK`): if a subset `S` of the
slice `𝓜_t` lies in the time-`t` image `φ(V × {t})` of one atlas chart, then
`|S|_{g_t} ≤ |V|_{g'_t}`. Each piece `θ_j(U_j × {t}) ⊆ S` of the supremum defining `|S|_{g_t}` is
carried by the transition into `φ` onto an open subset of `V` of the same volume
(`volume_eq_image_of_chartSliceImage_subset`), and disjoint pieces have disjoint images. -/
theorem sliceVolume_le_of_subset_chartSliceImage {φ : SpacetimeChart I 𝓜 𝓢.time}
    (hφ : φ ∈ 𝓢.atlas) {t : ℝ} (ht : t ∈ φ.times) {V : Set φ.Carrier} {S : Set 𝓜}
    (hS : S ⊆ 𝓢.chartSliceImage φ t V) :
    𝓢.sliceVolume t S ≤ riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) V := by
  classical
  refine iSup_le fun k => iSup_le fun θ => iSup_le fun hθ => iSup_le fun htθ =>
    iSup_le fun U => iSup_le fun hU => iSup_le fun hUS => iSup_le fun hdisj => ?_
  rcases isEmpty_or_nonempty φ.Carrier with hE | ⟨⟨w₀⟩⟩
  · have hU0 : ∀ j, U j = ∅ := fun j => eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨w, -, -, -⟩ := hS (hUS j ⟨z, hz, htθ j, rfl⟩)
      exact hE.false w
    simp [hU0]
  let f : ∀ j, (θ j).Carrier → φ.Carrier := fun j z =>
    if h : ∃ w, φ (w, ⟨t, ht⟩) = θ j (z, ⟨t, htθ j⟩) then h.choose else w₀
  have hf : ∀ j, ∀ z ∈ U j, φ (f j z, ⟨t, ht⟩) = θ j (z, ⟨t, htθ j⟩) := by
    intro j z hz
    obtain ⟨w, -, htw, hw⟩ := hS (hUS j ⟨z, hz, htθ j, rfl⟩)
    have hex : ∃ w, φ (w, ⟨t, ht⟩) = θ j (z, ⟨t, htθ j⟩) := ⟨w, hw⟩
    simp only [f, dite_eq_left hex]
    exact hex.choose_spec
  have hpiece := fun j => volume_eq_image_of_chartSliceImage_subset (hθ j) hφ (htθ j) ht (hU j)
    ((hUS j).trans hS) (f j) (hf j)
  have := borelSpace_borelOf φ.Carrier
  calc ∑ j, riemannianVolumeMeasure (𝓡 (θ j).dim) (θ j).Carrier ((θ j).metric t) (U j)
      = ∑ j, riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) (f j '' U j) :=
        Finset.sum_congr rfl fun j _ => (hpiece j).2.2.2
    _ = riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)
          (⋃ j ∈ (Finset.univ : Finset (Fin k)), f j '' U j) := by
        refine (measure_biUnion_finset (fun j _ l _ hjl => ?_)
          fun j _ => (hpiece j).2.2.1.measurableSet).symm
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz'⟩
        refine Set.disjoint_left.1 (hdisj hjl) ⟨z, hz, htθ j, rfl⟩ ⟨z', hz', htθ l, ?_⟩
        rw [← hf l z' hz', hzz', hf j z hz]
    _ ≤ riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) V :=
        measure_mono (iUnion₂_subset fun j _ => (hpiece j).2.1)

end RicciFlow.Geometry.RicciFlowSpacetime

namespace Bamler.MetricFlow

open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

namespace ChartRealization

/-! ### Volumes of chart balls -/

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- **Balls of positive radius in a `0`-dimensional manifold are points**: the manifold is
discrete, so distinct points are not joined by any path and have distance `∞`. -/
theorem riemannianBallOf_eq_singleton_of_dim_eq_zero (hn : n = 0)
    (g : SmoothRiemannianMetric (𝓡 n) M) (y : M) {a : ℝ} (ha : 0 < a) :
    riemannianBallOf g y a = {y} := by
  subst hn
  have : DiscreteTopology M := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) M
  ext z
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · by_contra hne
    have hE : IsEmpty (Path y z) := ⟨fun γ => hne ((isPreconnected_range γ.continuous).subsingleton
      ⟨0, γ.source⟩ ⟨1, γ.target⟩).symm⟩
    have htop : riemannianEDistOf g y z = ⊤ := by
      rw [edistOf_iInf]
      exact iInf_of_empty _
    have hz' : riemannianEDistOf g y z < ENNReal.ofReal a := hz
    rw [htop] at hz'
    exact not_top_lt hz'
  · rw [mem_singleton_iff] at hz
    subst hz
    change riemannianEDistOf g z z < ENNReal.ofReal a
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 ha

/-- The model volume `V_K(r)` of curvature `K ≤ 0` is monotone in the radius on `[0, ∞)`. -/
theorem modelVolume_mono_of_nonpos {K : ℝ} (hK : K ≤ 0) (d : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : modelVolume K d a ≤ modelVolume K d b := by
  unfold modelVolume
  apply intervalIntegral.integral_mono_interval le_rfl ha hab
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    unfold modelArea
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (euclideanUnitBallVolume_pos d).le)
      (pow_nonneg (modelRadius_nonneg hr.1.le ⟨hr.1.le, fun h => absurd h (not_lt.2 hK)⟩) _)
  · exact (modelArea_continuous _ d).intervalIntegrable _ _

/-- The model volume of curvature `-(R²)⁻¹` is positive at positive radii, in dimension `≥ 1`. -/
theorem modelVolume_neg_inv_sq_pos {d : ℕ} (hd : d ≠ 0) {R r : ℝ} (hr : 0 < r) :
    0 < modelVolume (-(R ^ 2)⁻¹) d r :=
  modelVolume_pos (Nat.one_le_iff_ne_zero.2 hd) hr
    ⟨hr.le, fun h => absurd h (not_lt.2 (neg_nonpos.2 (by positivity)))⟩

/-- **The volume constant of step (4)**: from `|B(y, R)| ≥ β` to `|B(y, s)| ≥ c`, with
`c = β` in dimension `0` (balls are points) and `c = (β/2) · V(s)/V(R)` in dimension `d ≥ 1`,
`V = V_{-(R²)⁻¹}` the volume of balls in the `d`-dimensional model space of curvature `-R⁻²`. -/
def ballVolumeConstant (d : ℕ) (R β s : ℝ) : ℝ :=
  if d = 0 then β else β / 2 * (modelVolume (-(R ^ 2)⁻¹) d s / modelVolume (-(R ^ 2)⁻¹) d R)

/-- The volume constant is positive. -/
theorem ballVolumeConstant_pos (d : ℕ) {R β s : ℝ} (hR : 0 < R) (hβ : 0 < β) (hs : 0 < s) :
    0 < ballVolumeConstant d R β s := by
  unfold ballVolumeConstant
  split_ifs with hd
  · exact hβ
  · have := modelVolume_neg_inv_sq_pos hd (R := R) hs
    have := modelVolume_neg_inv_sq_pos hd (R := R) hR
    positivity

variable [T2Space M] [SigmaCompactSpace M]

/-- **Step (4): Bishop–Gromov from the boundary radius.** Let the balls `B_g(y, a)`, `a < R`, be
relatively compact, `|Rm_g| ≤ R⁻²` on `B_g(y, R)` and `|B_g(y, R)| ≥ β > 0`. For `0 < s < R`,
`|B_g(y, s)| ≥ ballVolumeConstant n R β s`. The volume of `B(y, R)` is approached from below
by balls of radius `R₁ ∈ [s, R)`, to which the local Bishop–Gromov inequality on a relatively
compact ball (`ballVolume_cross_of_isCompact_closure`) applies; `V(R₁) ≤ V(R)` makes the
constant uniform. In dimension `0` all these balls are `{y}`. -/
theorem le_volume_ball_of_isCompact_closure (g : SmoothRiemannianMetric (𝓡 n) M) (y : M)
    {R β s : ℝ} (hR : 0 < R) (hβ : 0 < β) (hs : 0 < s) (hsR : s < R)
    (hcpt : ∀ a < R, IsCompact (closure (riemannianBallOf g y a)))
    (hRm : ∀ z ∈ riemannianBallOf g y R, curvDerivNorm 0 g z ≤ (R ^ 2)⁻¹)
    (hvol : ENNReal.ofReal β ≤ riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g y R)) :
    ENNReal.ofReal (ballVolumeConstant n R β s) ≤
      riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g y s) := by
  unfold ballVolumeConstant
  split_ifs with hn
  · rwa [riemannianBallOf_eq_singleton_of_dim_eq_zero hn g y hs,
      ← riemannianBallOf_eq_singleton_of_dim_eq_zero hn g y hR]
  set μ := riemannianVolumeMeasure (𝓡 n) M g with hμ
  set V : ℝ → ℝ := modelVolume (-(R ^ 2)⁻¹) n with hV
  let B : ℕ → Set M := fun m => riemannianBallOf g y (R - (R - s) / (m + 1))
  have hBmono : Monotone B := fun m m' hmm' => riemannianBallOf_mono g y (by
    have : (R - s) / ((m' : ℝ) + 1) ≤ (R - s) / (m + 1) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast by omega)
    linarith)
  have hBU : ⋃ m, B m = riemannianBallOf g y R := by
    refine subset_antisymm (iUnion_subset fun m => riemannianBallOf_mono g y (by
      have : 0 ≤ (R - s) / ((m : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
      linarith)) fun z hz => ?_
    have hz' : riemannianEDistOf g y z < ENNReal.ofReal R := hz
    have hne : riemannianEDistOf g y z ≠ ⊤ := ne_top_of_lt hz'
    have he0 : 0 ≤ (riemannianEDistOf g y z).toReal := ENNReal.toReal_nonneg
    have he : (riemannianEDistOf g y z).toReal < R := by
      rw [← ENNReal.ofReal_toReal hne] at hz'
      exact (ENNReal.ofReal_lt_ofReal_iff hR).1 hz'
    obtain ⟨m, hm⟩ := exists_nat_gt ((R - s) / (R - (riemannianEDistOf g y z).toReal))
    refine mem_iUnion.2 ⟨m, ?_⟩
    change riemannianEDistOf g y z < ENNReal.ofReal (R - (R - s) / (m + 1))
    have hRe : 0 < R - (riemannianEDistOf g y z).toReal := by linarith
    have hq : (R - s) / ((m : ℝ) + 1) < R - (riemannianEDistOf g y z).toReal := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hRe] at hm
      nlinarith
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hlt : ENNReal.ofReal (β / 2) < μ (riemannianBallOf g y R) :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hβ).2 (by linarith)) hvol
  rw [← hBU, hBmono.measure_iUnion] at hlt
  obtain ⟨m, hm⟩ := lt_iSup_iff.1 hlt
  set R₁ := R - (R - s) / ((m : ℝ) + 1) with hR₁
  have hsR₁ : s ≤ R₁ := by
    have : (R - s) / ((m : ℝ) + 1) ≤ R - s :=
      div_le_self (by linarith) (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
    linarith
  have hR₁R : R₁ < R := by
    have : 0 < (R - s) / ((m : ℝ) + 1) := div_pos (by linarith) (by positivity)
    linarith
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨hfin.symm ▸ hn⟩
  have hcross := ballVolume_cross_of_isCompact_closure g y (by positivity : (0 : ℝ) ≤ (R ^ 2)⁻¹)
    hs hsR₁ (show R₁ < (R₁ + R) / 2 by linarith) (hcpt _ (by linarith))
    (fun z hz => hRm z (riemannianBallOf_mono g y (by linarith) hz))
  rw [hfin] at hcross
  have hVs : 0 < V s := modelVolume_neg_inv_sq_pos hn hs
  have hVR₁ : 0 < V R₁ := modelVolume_neg_inv_sq_pos hn (hs.trans_le hsR₁)
  have hVle : V R₁ ≤ V R := modelVolume_mono_of_nonpos (neg_nonpos.2 (by positivity)) n
    (hs.le.trans hsR₁) hR₁R.le
  have h2 := mul_ofReal_div_le_of_cross hVR₁ hcross
  calc ENNReal.ofReal (β / 2 * (V s / V R))
      = ENNReal.ofReal (β / 2) * ENNReal.ofReal (V s / V R) :=
        ENNReal.ofReal_mul (by linarith)
    _ ≤ μ (B m) * ENNReal.ofReal (V s / V R₁) :=
        mul_le_mul' hm.le (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_left hVs.le hVR₁ hVle))
    _ ≤ μ (riemannianBallOf g y s) := h2

end ChartRealization

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A time of the chart interval at which the interval is a neighbourhood (in `ℝ`) is a time of
its relative interior in `I`. -/
theorem RegularChart.mem_openTimes_of_mem_nhds (ψ : F.RegularChart) {s : ℝ} (hs : ψ.times ∈ 𝓝 s) :
    s ∈ ψ.openTimes :=
  ⟨mem_of_mem_nhds hs, mem_nhdsWithin_of_mem_nhds hs⟩

/-- **Curvature transfer to a regular chart.** Let `ψ` be a regular chart through `x = ψ(y, t)`,
`t` in the relative interior of its interval, and `|Rm| ≤ K` on `P(x; A, -T⁻, T⁺)` in the
spacetime `R` (in every atlas chart, `RmBoundedOn`). Then `|Rm_{g'_s}|(z) ≤ K` at every chart
point `(z, s)` with `d_{g'_t}(y, z) < A`, `s ∈ [t - T⁻, t + T⁺]` and the segment between `t` and
`s` in the relative interior of the chart interval. -/
theorem RegularChart.curvDerivNorm_le_of_rmBoundedOn (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (ψ : F.RegularChart) {y : ψ.Carrier} {x : F.regularPart}
    (ht : ((x : F.SpaceTime).time : ℝ) ∈ ψ.openTimes) (hx : ψ.toSpaceTime (y, ⟨_, ht.1⟩) = x)
    {A Tm Tp K : ℝ}
    (hRm : (F.regularPartSpacetime hI hIn hcompat).RmBoundedOn
      ((F.regularPartSpacetime hI hIn hcompat).parabolicNbhd x A Tm Tp) K)
    {s : ℝ} (hs : s ∈ Icc ((x : F.SpaceTime).time - Tm) ((x : F.SpaceTime).time + Tp))
    (hseg : uIcc ((x : F.SpaceTime).time : ℝ) s ⊆ ψ.openTimes) {z : ψ.Carrier}
    (hz : riemannianEDistOf (ψ.metric (x : F.SpaceTime).time) y z < ENNReal.ofReal A) :
    curvDerivNorm 0 (ψ.metric s) z ≤ K := by
  have hs' : s ∈ ψ.openTimes := hseg right_mem_uIcc
  have hx' : ψ.toRegularPartChart (y, ⟨_, ht⟩) = x := Subtype.ext hx
  have hmem := RicciFlowSpacetime.chart_mem_parabolicNbhd
    (𝓢 := F.regularPartSpacetime hI hIn hcompat) ⟨ψ, rfl⟩ y z ht hs' hseg hz hs
  rw [hx'] at hmem
  exact hRm _ ⟨ψ, rfl⟩ (z, ⟨s, hs'⟩) hmem

/-- **One chart: the distance of the metric flow is at most the chart distance of `R`.** If
`a, b ∈ X_t` are regular, the distance `d_t(a, b)` is at most the one-chart distance of the
spacetime `R` (`chartSliceEDist`), since slice maps of regular charts are `1`-Lipschitz
(`RegularChart.edist_slice_le_riemannianEDistOf`). -/
theorem edist_le_chartSliceEDist_regularPartSpacetime (hI : I.OrdConnected)
    (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {t : I} (a b : F.Slice t) (ha : (⟨t, a⟩ : F.SpaceTime) ∈ F.regularPart)
    (hb : (⟨t, b⟩ : F.SpaceTime) ∈ F.regularPart) :
    edist a b ≤ (F.regularPartSpacetime hI hIn hcompat).chartSliceEDist t ⟨⟨t, a⟩, ha⟩
      ⟨⟨t, b⟩, hb⟩ := by
  refine le_iInf₂ fun φ hφ => le_iInf fun a' => le_iInf fun b' => le_iInf fun s =>
    le_iInf fun hs => le_iInf fun ha' => le_iInf fun hb' => ?_
  obtain ⟨ψ, rfl⟩ := hφ
  obtain ⟨s, hsmem⟩ := s
  change s = (t : ℝ) at hs
  subst hs
  have ha'' : ψ.toSpaceTime (a', ⟨t, hsmem.1⟩) = ⟨t, a⟩ := congrArg Subtype.val ha'
  have hb'' : ψ.toSpaceTime (b', ⟨t, hsmem.1⟩) = ⟨t, b⟩ := congrArg Subtype.val hb'
  have hpa : ψ.slice ⟨t, hsmem.1⟩ a' = a := eq_of_heq (SpaceTime.mk.inj ha'').2
  have hpb : ψ.slice ⟨t, hsmem.1⟩ b' = b := eq_of_heq (SpaceTime.mk.inj hb'').2
  rw [← hpa, ← hpb]
  exact ψ.edist_slice_le_riemannianEDistOf ⟨t, hsmem.1⟩ a' b'

/-- **The distance of the metric flow is at most the spacetime distance of `R`**:
`d_t(a, b) ≤ d_{g_t}(a, b)` for regular `a, b ∈ X_t`, where `d_{g_t}` is the chain distance of
the Ricci flow spacetime `regularPartSpacetime` (journal Definition 9.2), by the triangle
inequality along chains. -/
theorem edist_le_sliceEDist_regularPartSpacetime (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {t : I} (a b : F.Slice t) (ha : (⟨t, a⟩ : F.SpaceTime) ∈ F.regularPart)
    (hb : (⟨t, b⟩ : F.SpaceTime) ∈ F.regularPart) :
    edist a b ≤ (F.regularPartSpacetime hI hIn hcompat).sliceEDist t ⟨⟨t, a⟩, ha⟩
      ⟨⟨t, b⟩, hb⟩ := by
  refine le_iInf fun l => ?_
  induction l generalizing a with
  | nil => exact edist_le_chartSliceEDist_regularPartSpacetime hI hIn hcompat a b ha hb
  | cons z l ih =>
    obtain ⟨⟨s, c⟩, hz⟩ := z
    rw [RicciFlowSpacetime.chainEDist]
    by_cases hs : s = t
    · subst hs
      exact (edist_triangle a c b).trans (add_le_add
        (edist_le_chartSliceEDist_regularPartSpacetime hI hIn hcompat a c ha hz) (ih c hz))
    · have hne : (F.regularPartSpacetime hI hIn hcompat).time ⟨⟨s, c⟩, hz⟩ ≠ (t : ℝ) :=
        fun h => hs (Subtype.ext h)
      rw [RicciFlowSpacetime.chartSliceEDist_comm,
        (F.regularPartSpacetime hI hIn hcompat).chartSliceEDist_eq_top_of_time_ne hne, top_add]
      exact le_top

/-- **A regular chart over a parabolic neighbourhood** `P(x; A, -T⁻, T⁺)` of the regular part
(the conclusion of `UnscathedChartRealizationK`): `ψ(y, t) = x` for `t = t(x)`, the chart
interval contains the open window `(t - T⁻, t + T⁺) ∩ I` and is a neighbourhood of `t` in `I`,
the chart balls `B_{g'_t}(y, a)`, `a < A`, have compact closure, and `ψ_t` maps the chart ball
`B_{g'_t}(y, A)` onto a set containing the slice ball `B(x, A)` of the spacetime `R`. The window
is open, as in the chart of the proof of journal Lemma 9.23: a closed window would force a
uniform survival margin beyond its ends, which unscathedness does not give (R-CRK, RF-1). -/
structure RegularChart.IsChartOver (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (ψ : F.RegularChart) (y : ψ.Carrier) (x : F.regularPart) (A Tm Tp : ℝ) : Prop where
  /-- `t(x)` is a chart time. -/
  time_mem : ((x : F.SpaceTime).time : ℝ) ∈ ψ.times
  /-- `ψ(y, t(x)) = x`. -/
  apply_eq : ψ.toSpaceTime (y, ⟨_, time_mem⟩) = x
  /-- The chart interval is a neighbourhood of `t(x)` in `I`. -/
  nhdsWithin_time : ψ.times ∈ 𝓝[I] ((x : F.SpaceTime).time : ℝ)
  /-- The chart interval contains the open window `(t - T⁻, t + T⁺) ∩ I`. -/
  window : Ioo ((x : F.SpaceTime).time - Tm) ((x : F.SpaceTime).time + Tp) ∩ I ⊆ ψ.times
  /-- The chart balls of radius `a < A` at time `t(x)` have compact closure. -/
  isCompact_closure : ∀ a < A,
    IsCompact (closure (riemannianBallOf (ψ.metric (x : F.SpaceTime).time) y a))
  /-- The slice ball `B(x, A)` of `R` lies in the image of the chart ball `B_{g'_t}(y, A)`. -/
  cover : ∀ z ∈ (F.regularPartSpacetime hI hIn hcompat).sliceBall x A,
    ∃ w ∈ riemannianBallOf (ψ.metric (x : F.SpaceTime).time) y A,
      ψ.toSpaceTime (w, ⟨_, time_mem⟩) = z

/-- **The named statement `UnscathedChartRealizationK` (status K): steps (1)–(2) of
`ChartRealizationK`.** For a metric flow over a non-degenerate interval whose regular charts are
compatible (so that the regular part is the Ricci flow spacetime `regularPartSpacetime`, journal
Theorem 9.12(a)), every unscathed parabolic neighbourhood `P(x; A, -T⁻, T⁺)` of a regular point,
`A > 0`, carries a regular chart over it (`RegularChart.IsChartOver`): the slice ball `B(x, A)`
flowed along `∂_t` over a relatively open time interval of `I` containing the open window
`(t - T⁻, t + T⁺) ∩ I` and a neighbourhood of `t` (the convex hull of the two; see the module
docstring). One flow, no sequence, no curvature or volume. The window of `IsChartOver` is open
(R-CRK, RF-1): with the closed window the statement would ask for a uniform survival margin
beyond the window, which unscathedness does not give. -/
def UnscathedChartRealizationK : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (x : F.regularPart) (A Tm Tp : ℝ), 0 < A →
    (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x A Tm Tp →
    ∃ (ψ : F.RegularChart) (y : ψ.Carrier), ψ.IsChartOver hI hIn hcompat y x A Tm Tp

namespace RegularChart.IsChartOver

variable {hI : I.OrdConnected} {hIn : I.Nontrivial}
  {hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart}
  {ψ : F.RegularChart} {y : ψ.Carrier} {x : F.regularPart} {A Tm Tp : ℝ}

/-- `t(x)` lies in the relative interior of the chart interval. -/
theorem mem_openTimes (hψ : ψ.IsChartOver hI hIn hcompat y x A Tm Tp) :
    ((x : F.SpaceTime).time : ℝ) ∈ ψ.openTimes :=
  ⟨hψ.time_mem, hψ.nhdsWithin_time⟩

/-- **Step (3) for a chart over `P`: `|B(x, A)|_{g_t} ≤ |B_{g'_t}(y, A)|`.** -/
theorem sliceVolume_le (hψ : ψ.IsChartOver hI hIn hcompat y x A Tm Tp) :
    (F.regularPartSpacetime hI hIn hcompat).sliceVolume ((x : F.SpaceTime).time : ℝ)
        ((F.regularPartSpacetime hI hIn hcompat).sliceBall x A) ≤
      riemannianVolumeMeasure (𝓡 ψ.dim) ψ.Carrier (ψ.metric (x : F.SpaceTime).time)
        (riemannianBallOf (ψ.metric (x : F.SpaceTime).time) y A) := by
  refine RicciFlowSpacetime.sliceVolume_le_of_subset_chartSliceImage
    (𝓢 := F.regularPartSpacetime hI hIn hcompat) (φ := ψ.toRegularPartChart) ⟨ψ, rfl⟩
    hψ.mem_openTimes fun z hz => ?_
  obtain ⟨w, hw, hwz⟩ := hψ.cover z hz
  exact ⟨w, hw, hψ.mem_openTimes, Subtype.ext hwz⟩

/-- **The bounds of Definition 9.20 from a chart over the unscathed `P(x; R)`** (steps (3), (4)
and the curvature transfer, for one flow). Let `ψ` be a chart over `P(x; R) = P(x; R, -R², R²)`,
`|Rm| ≤ R⁻²` on `P(x; R)` and `|B(x, R)|_{g_t} ≥ β > 0`. For `0 < ρ ≤ R/2` with
`[t - δ, t + δ] ⊆ I` for some `δ > ρ²`, the chart flow of `ψ` at `(y, t)` satisfies the bounds of
Definition 9.20 at scale `ρ` with volume `ballVolumeConstant (dim ψ) R β (ρ/2)`. -/
theorem bounds {R : ℝ} (hψ : ψ.IsChartOver hI hIn hcompat y x R (R ^ 2) (R ^ 2)) (hR : 0 < R)
    (hRm : (F.regularPartSpacetime hI hIn hcompat).RmBoundedOn
      ((F.regularPartSpacetime hI hIn hcompat).parabolicBall x R) (R ^ 2)⁻¹)
    {β : ℝ} (hβ : 0 < β)
    (hvol : ENNReal.ofReal β ≤ (F.regularPartSpacetime hI hIn hcompat).sliceVolume
      ((x : F.SpaceTime).time : ℝ) ((F.regularPartSpacetime hI hIn hcompat).sliceBall x R))
    {ρ δ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R / 2) (hρδ : ρ ^ 2 < δ)
    (hδ : Icc ((x : F.SpaceTime).time - δ) ((x : F.SpaceTime).time + δ) ⊆ I) :
    (ψ.toChartFlow y (x : F.SpaceTime).time).Bounds ρ
      (ChartRealization.ballVolumeConstant ψ.dim R β (ρ / 2)) := by
  set t : ℝ := ((x : F.SpaceTime).time : ℝ) with ht
  have hρR2 : ρ ^ 2 < R ^ 2 := by nlinarith
  have hwin : Ioo (t - min δ (R ^ 2)) (t + min δ (R ^ 2)) ⊆ ψ.times := fun s hs =>
    hψ.window ⟨⟨by linarith [hs.1, min_le_right δ (R ^ 2)],
      by linarith [hs.2, min_le_right δ (R ^ 2)]⟩,
      hδ ⟨by linarith [hs.1, min_le_left δ (R ^ 2)], by linarith [hs.2, min_le_left δ (R ^ 2)]⟩⟩
  have hρm : ρ ^ 2 < min δ (R ^ 2) := lt_min hρδ hρR2
  have hopen : Icc (t - ρ ^ 2) (t + ρ ^ 2) ⊆ ψ.openTimes := fun s hs =>
    ψ.mem_openTimes_of_mem_nhds (mem_of_superset (Ioo_mem_nhds (by linarith [hs.1])
      (by linarith [hs.2])) hwin)
  have htw : t ∈ Icc (t - ρ ^ 2) (t + ρ ^ 2) :=
    ⟨by linarith [sq_nonneg ρ], by linarith [sq_nonneg ρ]⟩
  have hcurv : ∀ s ∈ Icc (t - ρ ^ 2) (t + ρ ^ 2), ∀ z ∈ riemannianBallOf (ψ.metric t) y R,
      curvDerivNorm 0 (ψ.metric s) z ≤ (R ^ 2)⁻¹ := fun s hs z hz =>
    ψ.curvDerivNorm_le_of_rmBoundedOn hI hIn hcompat hψ.mem_openTimes hψ.apply_eq hRm
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ ((uIcc_subset_Icc htw hs).trans hopen) hz
  refine ⟨ψ.isRicciFlowOn.mono ((hopen).trans ψ.openTimes_subset),
    hψ.isCompact_closure ρ (by linarith), fun s hs z hz => ?_, ?_⟩
  · exact (hcurv s hs z (riemannianBallOf_mono _ y (by linarith) hz)).trans
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le (by linarith) 2))
  · exact ChartRealization.le_volume_ball_of_isCompact_closure (ψ.metric t) y hR hβ
      (by positivity) (by linarith) hψ.isCompact_closure (hcurv t htw)
      (hvol.trans hψ.sliceVolume_le)

end RegularChart.IsChartOver

/-- **The bridge to Lemma 9.19(a) for one chart over `P` (R-AIR3 AD-2).** Let `ψ` be a chart
over the backward parabolic neighbourhood `P(x; r, -T)` (`IsChartOver` with `T⁺ = 0`) of a regular
point `x` of time `t₂ = t(x)`, `x = ψ(p, t₂)`; let `t₁ ≤ t₂` be a time of `I` with `t₂ - T < t₁`,
`|Rm| ≤ r⁻²` on `P(x; r, -(t₂ - t₁))` (in every atlas chart) and `t₂ - t₁ ≤ A r²`. Then `t₁` is a
chart time, the closure of `B_{g'_{t₂}}(p, r/2)` is compact, `|Rm| ≤ (r/2)⁻²` on the chart
neighbourhood `P(p; r/2, -(t₂ - t₁))`, and `t₂ - t₁ ≤ 4A (r/2)²`: the hypotheses of
`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt` with `(r, A) ↦ (r/2, 4A)`.
The window must reach strictly below `t₁`: the curvature bound is read in atlas charts, whose
times are relatively open, so a bound at the bottom slice itself would need the time continuity
of `|Rm|` along the chart. -/
theorem RegularChart.IsChartOver.kernelSpeed {hI : I.OrdConnected} {hIn : I.Nontrivial}
    {hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart}
    {ψ : F.RegularChart} {p : ψ.Carrier} {x : F.regularPart} {r T A : ℝ}
    (hψ : ψ.IsChartOver hI hIn hcompat p x r T 0) (hr : 0 < r) (t₁ : I)
    (h₁₂ : t₁ ≤ (x : F.SpaceTime).time) (hT : ((x : F.SpaceTime).time : ℝ) - T < t₁)
    (hRm : (F.regularPartSpacetime hI hIn hcompat).RmBoundedOn
      ((F.regularPartSpacetime hI hIn hcompat).parabolicNbhd x r
        ((x : F.SpaceTime).time - t₁) 0) (r ^ 2)⁻¹)
    (hA : ((x : F.SpaceTime).time : ℝ) - t₁ ≤ A * r ^ 2) :
    ∃ _ : (t₁ : ℝ) ∈ ψ.times,
      IsCompact (closure {y | riemannianEDistOf (ψ.metric (x : F.SpaceTime).time) p y <
        ENNReal.ofReal (r / 2)}) ∧
      (∀ z ∈ StdParabolic.parabolicNbhd ψ.metric p (x : F.SpaceTime).time (r / 2)
          (-(((x : F.SpaceTime).time : ℝ) - t₁)),
        curvDerivNorm 0 (ψ.metric z.1) z.2 ≤ ((r / 2) ^ 2)⁻¹) ∧
      ((x : F.SpaceTime).time : ℝ) - t₁ ≤ 4 * A * (r / 2) ^ 2 := by
  set t : ℝ := ((x : F.SpaceTime).time : ℝ) with ht
  have h₁₂' : (t₁ : ℝ) ≤ t := h₁₂
  have hopen : Icc (t₁ : ℝ) t ⊆ ψ.openTimes := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h]
      exact hψ.mem_openTimes
    have hsI : s ∈ I := hI.out t₁.2 (x : F.SpaceTime).time.2 hs
    refine ⟨hψ.window ⟨⟨by linarith [hs.1], by linarith⟩, hsI⟩,
      mem_nhdsWithin.2 ⟨Ioo (t - T) t, isOpen_Ioo, ⟨by linarith [hs.1], h⟩, fun q hq => ?_⟩⟩
    exact hψ.window ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, hq.2⟩
  refine ⟨(hopen ⟨le_rfl, h₁₂'⟩).1, hψ.isCompact_closure (r / 2) (by linarith), ?_,
    hA.trans_eq (by ring)⟩
  rintro ⟨s, z⟩ ⟨hs, hz⟩
  have hs' : s ∈ Icc (t₁ : ℝ) t := by
    rw [show t + -(t - t₁) = t₁ by ring, uIcc_comm, uIcc_of_le h₁₂'] at hs
    exact hs
  refine (ψ.curvDerivNorm_le_of_rmBoundedOn hI hIn hcompat hψ.mem_openTimes hψ.apply_eq hRm
    ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ ((uIcc_subset_Icc ⟨h₁₂', le_rfl⟩ hs').trans hopen)
    (hz.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))).trans ?_
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 2)

/-- **The bridge to Lemma 9.19(a) (R-AIR3 AD-2): the chart hypotheses from an unscathed `P`.**
Modulo `UnscathedChartRealizationK`: let the backward parabolic neighbourhood `P(x; r, -T)` of a
regular point `x` (time `t₂ = t(x)`) be unscathed in `R`, and `t₁`, `|Rm|` and `A` as in
`RegularChart.IsChartOver.kernelSpeed`. Then some regular chart `ψ` has `t₁, t₂` as chart times
and `x = ψ(p, t₂)`, and satisfies the hypotheses of
`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt` with `(r, A) ↦ (r/2, 4A)`. -/
theorem RegularChart.exists_kernelSpeedChart_of_unscathed (hK : UnscathedChartRealizationK.{u})
    (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (x : F.regularPart) {r T A : ℝ} (hr : 0 < r)
    (hunsc : (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x r T 0) (t₁ : I)
    (h₁₂ : t₁ ≤ (x : F.SpaceTime).time) (hT : ((x : F.SpaceTime).time : ℝ) - T < t₁)
    (hRm : (F.regularPartSpacetime hI hIn hcompat).RmBoundedOn
      ((F.regularPartSpacetime hI hIn hcompat).parabolicNbhd x r
        ((x : F.SpaceTime).time - t₁) 0) (r ^ 2)⁻¹)
    (hA : ((x : F.SpaceTime).time : ℝ) - t₁ ≤ A * r ^ 2) :
    ∃ (ψ : F.RegularChart) (p : ψ.Carrier) (_ : (t₁ : ℝ) ∈ ψ.times)
      (h₂ : ((x : F.SpaceTime).time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (p, ⟨_, h₂⟩) = x ∧
      IsCompact (closure {y | riemannianEDistOf (ψ.metric (x : F.SpaceTime).time) p y <
        ENNReal.ofReal (r / 2)}) ∧
      (∀ z ∈ StdParabolic.parabolicNbhd ψ.metric p (x : F.SpaceTime).time (r / 2)
          (-(((x : F.SpaceTime).time : ℝ) - t₁)),
        curvDerivNorm 0 (ψ.metric z.1) z.2 ≤ ((r / 2) ^ 2)⁻¹) ∧
      ((x : F.SpaceTime).time : ℝ) - t₁ ≤ 4 * A * (r / 2) ^ 2 := by
  obtain ⟨ψ, p, hψ⟩ := hK F hI hIn hcompat x r T 0 hr hunsc
  obtain ⟨h₁, hc, hcurv, hA'⟩ := hψ.kernelSpeed hr t₁ h₁₂ hT hRm hA
  exact ⟨ψ, p, h₁, hψ.time_mem, hψ.apply_eq, hc, hcurv, hA'⟩

namespace SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- In the setting of Section 9.4 the actual time domains are the intervals `I o`. -/
theorem Setting.times_eq {H : ℝ≥0} (hS : Setting P C J H) (o : Option ℕ) :
    (P o).times = I o :=
  (P o).subset.antisymm (hS.fullyDefined o)

/-- **Step (6): a uniform time window.** In the setting of Section 9.4, for a witness of smooth
convergence at `x_∞` with `t(x_∞) < sup I^∞`, there is `δ > 0` with
`[t(x_k) - δ, t(x_k) + δ] ⊆ I^k` for large `k`: `I^∞` is left-open, so `t(x_∞)` is interior to
a compact `[s', s] ⊆ I^∞`, which lies in `I^k` for large `k` (convergence on compact
time-intervals), and `t(x_k) → t(x_∞)`. -/
theorem Setting.exists_eventually_Icc_subset_times {H : ℝ≥0} (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ δ > 0, ∀ᶠ k in atTop,
      Icc (((w.point k).time : ℝ) - δ) ((w.point k).time + δ) ⊆ (P (some k)).times := by
  obtain ⟨s, hs, hts⟩ := hlt
  have htI : (xInf.time : ℝ) ∈ I none := (P none).subset xInf.time.2
  obtain ⟨s', hs', hs't⟩ := hS.leftOpen none _ htI
  obtain ⟨-, hev, -⟩ := hS.converges s' s ((hS.ordConnected none).out hs' hs)
  have h1 : 0 < (xInf.time : ℝ) - s' := by linarith
  have h2 : 0 < s - xInf.time := by linarith
  set δ := min ((xInf.time : ℝ) - s') (s - xInf.time) / 2 with hδ
  have hδ1 : δ ≤ ((xInf.time : ℝ) - s') / 2 := by
    rw [hδ]
    exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hδ2 : δ ≤ (s - xInf.time) / 2 := by
    rw [hδ]
    exact div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have hδpos : 0 < δ := half_pos (lt_min h1 h2)
  have htend : Tendsto (fun k => ((w.point k).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)) :=
    w.converges.1
  have hnear := htend.eventually (Ioo_mem_nhds (show (xInf.time : ℝ) - δ < xInf.time by linarith)
    (show (xInf.time : ℝ) < xInf.time + δ by linarith))
  refine ⟨δ, hδpos, ?_⟩
  filter_upwards [hev, hnear] with k hk hk'
  intro q hq
  rw [hS.times_eq]
  exact hk.1 ⟨by linarith [hq.1, hk'.1], by linarith [hq.2, hk'.2]⟩

/-- **The volume clause of Definition 9.20 as a uniform lower bound**: `liminf_k |B(x_k, r)| > 0`
gives `β > 0` with `|B(x_k, r)| ≥ β` for large `k`. -/
theorem Witness.exists_eventually_ofReal_le_regularBallVolume
    (w : Witness C J hI hIn hcompat xInf) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ k in atTop,
      ENNReal.ofReal β ≤ regularBallVolume hI hIn hcompat (some k) (w.point k) w.scale := by
  obtain ⟨β, -, hβ0, hβ⟩ := ENNReal.lt_iff_exists_real_btwn.1 w.volume
  exact ⟨β, ENNReal.ofReal_pos.1 hβ0, (eventually_lt_of_lt_liminf hβ).mono fun _ h => h.le⟩

/-- **Pigeonhole along `atTop`**: if for large `k` some `i` of a finite set `s` has `p i k`, then
some `i ∈ s` has `p i k` for infinitely many `k`. -/
theorem exists_mem_frequently_of_eventually_exists_mem {ι : Type*} (s : Finset ι)
    {p : ι → ℕ → Prop} (h : ∀ᶠ k in atTop, ∃ i ∈ s, p i k) : ∃ i ∈ s, ∃ᶠ k in atTop, p i k := by
  by_contra hne
  have hall : ∀ᶠ k in atTop, ∀ i ∈ s, ¬ p i k :=
    (eventually_all_finset s).2 fun i hi => not_frequently.1 fun hf => hne ⟨i, hi, hf⟩
  obtain ⟨k, ⟨i, hi, hp⟩, hk⟩ := (h.and hall).exists
  exact hk i hi hp

/-- **Steps (3), (4) and (6) for each large `k`, with the chart window** (modulo
`UnscathedChartRealizationK`). In the setting of Section 9.4, let `w` be a witness of smooth
convergence at `x_∞` with `t(x_∞) < sup I^∞`, and `r` the witness scale. There are `ρ, β > 0` such
that for large `k` the reduced K gives a regular chart `ψ` of `X^k` over the unscathed `P(x_k; r)`
with `ψ(y, t(x_k)) = x_k`, of dimension `d ≤ ⌊H/4⌋` (journal Proposition 9.18, IC-38), whose chart
flow at `(y, t(x_k))` satisfies the bounds of Definition 9.20 at scale `ρ` with volume constant
`ballVolumeConstant d r β (ρ/2)` (`RegularChart.IsChartOver.bounds`), and whose chart interval
has `[t(x_k) - ρ², t(x_k) + ρ²]` in its relative interior. Here `δ` is the uniform window of
step (6), `β` the volume bound of Definition 9.20 and `ρ = min(r/2, √(δ/2))`, so `ρ² < δ` and
`ρ² < r²`: the closed window lies in the open interval `(t - m, t + m) ⊆ I'`, `m = min(δ, r²)`,
where `I'` is the chart interval and `t = t(x_k)` (the open window of the chart over `P(x_k; r)`,
cut down to `[t - δ, t + δ] ⊆ I^k`). -/
theorem Witness.eventually_exists_chart_bounds_window (hK : UnscathedChartRealizationK.{u})
    {H : ℝ≥0} (hS : Setting P C J H) (w : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ ρ β : ℝ, 0 < ρ ∧ 0 < β ∧ ∀ᶠ k in atTop, ∃ d ∈ Finset.range (⌊(H : ℝ) / 4⌋₊ + 1),
      ∃ (ψ : (P (some k)).flow.RegularChart) (hn : ψ.dim = d) (y : ψ.Carrier)
        (ht : ((w.point k).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (y, ⟨_, ht⟩) = w.point k ∧
          ((ψ.toChartFlow y (w.point k).time).castDim hn).Bounds ρ
            (ChartRealization.ballVolumeConstant d w.scale β (ρ / 2)) ∧
          Icc (((w.point k).time : ℝ) - ρ ^ 2) ((w.point k).time + ρ ^ 2) ⊆ ψ.openTimes := by
  obtain ⟨δ, hδ, hwin⟩ := hS.exists_eventually_Icc_subset_times w hlt
  obtain ⟨β, hβ, hvol⟩ := w.exists_eventually_ofReal_le_regularBallVolume
  set R := w.scale with hRdef
  have hR : 0 < R := w.scale_pos
  set ρ := min (R / 2) (Real.sqrt (δ / 2)) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (Real.sqrt_pos.2 (by linarith))
  have hρR : ρ ≤ R / 2 := min_le_left _ _
  have hρδ : ρ ^ 2 < δ := by
    have h2 : ρ ^ 2 ≤ δ / 2 :=
      calc ρ ^ 2 ≤ Real.sqrt (δ / 2) ^ 2 := pow_le_pow_left₀ hρ.le (min_le_right _ _) 2
        _ = δ / 2 := Real.sq_sqrt (by linarith)
    linarith
  have hρm : ρ ^ 2 < min δ (R ^ 2) := lt_min hρδ (by nlinarith)
  set N := ⌊(H : ℝ) / 4⌋₊ with hN
  refine ⟨ρ, β, hρ, hβ, ?_⟩
  filter_upwards [w.unscathed, w.curvature, hvol, hwin] with k hunsc hcurv hvk hwk
  obtain ⟨hreg, hunsc⟩ := hunsc
  obtain ⟨_, hcurv⟩ := hcurv
  rw [regularBallVolume, dite_eq_left hreg] at hvk
  obtain ⟨ψ, y, hψ⟩ := hK (P (some k)).flow (hI (some k)) (hIn (some k)) (hcompat (some k))
    ⟨w.point k, hreg⟩ R (R ^ 2) (R ^ 2) hR hunsc
  have hb := hψ.bounds hR hcurv hβ hvk hρ hρR hρδ hwk
  have hsub : Ioo (((w.point k).time : ℝ) - min δ (R ^ 2)) ((w.point k).time + min δ (R ^ 2)) ⊆
      ψ.times := by
    refine fun q hq => hψ.window ⟨⟨?_, ?_⟩, ?_⟩
    · linarith [hq.1, min_le_right δ (R ^ 2)]
    · linarith [hq.2, min_le_right δ (R ^ 2)]
    · exact hwk ⟨by linarith [hq.1, min_le_left δ (R ^ 2)],
        by linarith [hq.2, min_le_left δ (R ^ 2)]⟩
  have hnhds : ∀ q ∈ Icc (((w.point k).time : ℝ) - ρ ^ 2) ((w.point k).time + ρ ^ 2),
      ψ.times ∈ 𝓝 q := fun q hq => mem_of_superset (Ioo_mem_nhds
    (show ((w.point k).time : ℝ) - min δ (R ^ 2) < q by linarith [hq.1])
    (show q < (w.point k).time + min δ (R ^ 2) by linarith [hq.2])) hsub
  have hIl : ∀ q ∈ (P (some k)).times, ∃ q' ∈ (P (some k)).times, q' < q := by
    rw [hS.times_eq]
    exact hS.leftOpen (some k)
  have hdim : ψ.dim ≤ N := ψ.dim_le_floor_of_isHConcentrated (hS.ordConnected_times (some k))
    hIl (hS.hConcentrated (some k)) (hS.almostAlwaysIntrinsic k) y (w.point k).time
    hψ.time_mem (hnhds _ ⟨by linarith [sq_nonneg ρ], by linarith [sq_nonneg ρ]⟩)
  exact ⟨ψ.dim, Finset.mem_range.2 (Nat.lt_succ_of_le hdim), ψ, rfl, y, hψ.time_mem,
    hψ.apply_eq, (ChartFlow.bounds_cast rfl _).2 hb,
    fun q hq => ψ.mem_openTimes_of_mem_nhds (hnhds q hq)⟩

/-- **`ChartRealizationK` from `UnscathedChartRealizationK`** (steps (3)–(6) proved). For large
`k` the reduced K gives a chart over the unscathed `P(x_k; r)`, `r` the witness scale; with the
uniform window `δ` of step (6), the volume bound `β` of Definition 9.20 and
`ρ = min(r/2, √(δ/2))`, the chart flow satisfies the bounds of Definition 9.20 at scale `ρ`
(`RegularChart.IsChartOver.bounds`: steps (3) and (4) and the curvature transfer). Its dimension
is at most `⌊H/4⌋` (journal Proposition 9.18, IC-38), so one dimension `n` occurs infinitely
often (step (5)), and the volume constant depends only on `n`, `r`, `β` and `ρ`. The large-`k`
part is `Witness.eventually_exists_chart_bounds_window`, whose chart window is not needed here. -/
theorem chartRealizationK_of_unscathedChartRealization (hK : UnscathedChartRealizationK.{u}) :
    ChartRealizationK.{u, v} := by
  intro I P A C J H hS hI hIn hcompat xInf w hlt
  obtain ⟨ρ, β, hρ, hβ, hev⟩ := w.eventually_exists_chart_bounds_window hK hS hlt
  obtain ⟨d, -, hfreq⟩ := exists_mem_frequently_of_eventually_exists_mem _ hev
  refine ⟨d, ρ, ChartRealization.ballVolumeConstant d w.scale β (ρ / 2), hρ,
    ChartRealization.ballVolumeConstant_pos d w.scale_pos hβ (half_pos hρ),
    hfreq.mono fun k hk => ?_⟩
  obtain ⟨ψ, hn, y, ht, happ, hb, -⟩ := hk
  exact ⟨ψ, hn, y, ht, happ, hb⟩

/-- **From Definition 9.20 to a local smooth limit, modulo `UnscathedChartRealizationK` only**
(the IC-32 corollary `Witness.exists_localFlowLimit` with its hypothesis `ChartRealizationK`
reduced by `chartRealizationK_of_unscathedChartRealization`). In the setting of Section 9.4, let
the convergence be smooth at `x_∞` (witness `w`) with `t(x_∞) < sup I^∞`. Then there are a
dimension `n`, `r, α > 0`, a subsequence `φ₀` and regular charts of `X^{φ₀ k}` through
`x_{φ₀ k}` whose chart flows `c k` satisfy the bounds of Definition 9.20; if `n ≠ 0`, the chart
flows restricted to the base balls and shifted in time subconverge locally smoothly on the
two-sided window `[-r²/3, r²/3]` (`LocalFlowLimit`). -/
theorem Witness.exists_localFlowLimit_of_unscathedChartRealization
    (hK : UnscathedChartRealizationK.{u}) {H : ℝ≥0} (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (α : ℝ), 0 < α ∧ ∃ (φ₀ : ℕ → ℕ) (c : ℕ → ChartFlow.{u} n),
      StrictMono φ₀ ∧
      (∀ k, (c k).Bounds r α ∧ ∃ (ψ : (P (some (φ₀ k))).flow.RegularChart) (hn : ψ.dim = n)
        (y : ψ.Carrier) (ht : ((w.point (φ₀ k)).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (y, ⟨_, ht⟩) = w.point (φ₀ k) ∧
          c k = (ψ.toChartFlow y (w.point (φ₀ k)).time).castDim hn) ∧
      (n ≠ 0 → Nonempty (LocalFlowLimit
        (M := fun k => baseBall (c k).metric (c k).time (c k).point r)
        (fun k => (ballSolution (c k).metric (c k).time (c k).point r (r ^ 2)
          (pow_pos hr 2)).base.metric)
        (fun k => baseBallCenter (c k).metric (c k).time (c k).point hr)
        (neg_lt_div_three (pow_pos hr 2)) (terminalRadius n r / 8)
        (3 * terminalRadius n r / 2))) :=
  Witness.exists_localFlowLimit (chartRealizationK_of_unscathedChartRealization.{u, v} hK) hS w
    hlt

end SmoothConvergence

end Bamler.MetricFlow

end

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartRealization
import RicciFlow.Bamler.MetricFlow.SliceEDistComparison
import DifferentialGeometry.Geometry.Comparison.BallCapture
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-!
# One chart's bounds give the clauses of Definition 9.20 in the regular part (lane G2)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4:
the clauses of Definition 9.20 (`Def_smooth_convergence`) at a point of a regular chart, read in
the Ricci flow spacetime `R` of the regular part (journal Theorem 9.12(a),
`regularPartSpacetime`), from the bounds of Definition 9.20 in that one chart
(`ChartFlow.Bounds`). This is the generic bridge G2 of scout S-DOM's route A′ to the domain clause
of Theorem 9.21 in atlas form ("`R*` is open and `R* ⊆ R^∞`" below `sup I^∞`): the export of
Lemma 9.23 carries chart bounds at stage points, and G2 turns them into Definition 9.20's
clauses at the stage points themselves.

Let `φ` be a regular chart (journal Definition 9.11), `a` a chart point and `s` a relatively
interior chart time. If the chart flow of `φ` at `(a, s)` has the bounds of Definition 9.20 at
scale `ρ` with volume `α` (`ChartFlow.Bounds ρ α`: the ball `B_{g'_s}(a, ρ)` is relatively
compact, `|Rm| ≤ ρ⁻²` on it over `[s - ρ², s + ρ²]`, and `|B_{g'_s}(a, ρ/2)| ≥ α`), and the window
`[s - ρ², s + ρ²]` lies in the relatively interior chart times, then at `x = φ(a, s)` and scale
`ρ/2`: `x ∈ R`, `P(x; ρ/2)` is unscathed in `R` (journal Definition 9.6), `|Rm| ≤ (ρ/2)⁻²` on
`P(x; ρ/2)`, and `|B(x, ρ/2)| ≥ α`.

## Main results (all label P)

For one metric flow `F` with compatible regular charts:
- `RegularChart.sliceBall_subset_image_riemannianBallOf` (**capture**): if `B_{g'_s}(a, ρ)` is
  relatively compact, the slice ball `B(φ(a, s), ρ/2)` of `R` lies in `φ(B_{g'_s}(a, ρ) × {s})`.
  The slice ball is a ball of the slice manifold `R_s ∩ {dim = n}`
  (`SliceManifold.sliceEDist_eq_riemannianEDistOf`), the slice map `ι_φ` is a local isometry
  (`RegularChart.inner_sliceMetric_toSliceManifold`), and DifferentialGeometry's ball capture
  for partial diffeomorphisms (`PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower`)
  captures the ball of radius `ρ/2` in the image of the compact closed chart ball of that radius.
- `RegularChart.curvDerivNorm_eq_curvDerivNorm_sliceMetric`,
  `RegularChart.rmBoundedOn_of_curvDerivNorm_le` (**curvature naturality**): `|Rm|` read in a
  regular chart at a relatively interior time is `|Rm|` of the slice metric at the slice point
  (`localPullMetric_sliceMetric` and `curvDerivNorm_localPullMetric`), so a bound read in one
  chart holds in every chart of the atlas of `R` (`RmBoundedOn`). No compatibility of charts is
  used for this step.
- `RegularChart.volume_riemannianBallOf_le_sliceVolume`: the chart ball volume is at most the
  slice volume of the slice ball of the same radius (`le_sliceVolume`, `sliceEDist_le`).
- `RegularChart.isUnscathed_of_bounds`, `RegularChart.rmBoundedOn_parabolicBall_of_bounds`: the
  unscathed and curvature clauses at scale `ρ/2`, from capture, `survivesTo_chart`, the
  uniqueness of survival and curvature naturality.

For the sequence of Section 9.4 (`SmoothConvergence`, the statements of scout S-DOM's probe,
verbatim):
- `regularSliceBall_subset_image`, `rmBoundedOn_of_regularChart`,
  `volume_ball_le_regularBallVolume`: the three sub-lemmas in the notation of Definition 9.20;
- `regularClauses_of_bounds` (**G2**): Definition 9.20's clauses at `φ(a, s)` in `R^o` at scale
  `ρ/2` with volume at least `α`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow

attribute [local instance] borelOf

variable {I : Set ℝ} {F : MetricFlow.{u} I}

namespace RegularChart

/-- **Curvature of a regular chart is curvature of the slice metric** (journal Theorem 9.12(a)):
for `t` a relatively interior chart time of `φ` and `dim φ = n`, `|∇^k Rm|_{g'_{φ,t}}(a)` is
`|∇^k Rm|` of the slice metric of `R_t ∩ {dim = n}` at the slice point `ι_φ(a)`. The slice map is
a local isometry (`localPullMetric_sliceMetric`) and curvature norms are natural under local
isometries (`curvDerivNorm_localPullMetric`). Used for curvature naturality in G2 (scout
S-DOM, route A′, for Definition 9.20 and Theorem 9.21). -/
theorem curvDerivNorm_eq_curvDerivNorm_sliceMetric (φ : F.RegularChart) {t : ℝ}
    (ht : t ∈ φ.openTimes) {n : ℕ} (hn : φ.dim = n) (k : ℕ) (a : φ.Carrier) :
    curvDerivNorm k (φ.metric t) a =
      curvDerivNorm k (SliceManifold.metric F t n) (φ.toSliceManifold ht hn a) := by
  subst hn
  rw [← curvDerivNorm_localPullMetric (SliceManifold.metric F t φ.dim)
    (φ.toSliceManifold ht rfl) (φ.isLocalDiffeomorph_toSliceManifold ht rfl) k a,
    localPullMetric_sliceMetric]

variable (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- **Capture** (lane G2, scout S-DOM): if the chart ball `B_{g'_s}(a, ρ)` of a regular chart `φ`
at a relatively interior chart time `s` is relatively compact, the slice ball `B(φ(a, s), ρ/2)` of
the regular part `R` (journal Definition 9.2, Theorem 9.12(a)) lies in the chart image
`φ(B_{g'_s}(a, ρ) × {s})`. The slice ball is a ball of the slice manifold, and the slice map,
a local isometry, captures it (DifferentialGeometry's ball capture). Used for the unscathed and
curvature clauses of Definition 9.20 (Theorem 9.21). -/
theorem sliceBall_subset_image_riemannianBallOf (φ : F.RegularChart) (a : φ.Carrier) {s : ℝ}
    (hs : s ∈ φ.openTimes) {ρ : ℝ} (hρ : 0 < ρ)
    (hc : IsCompact (closure (riemannianBallOf (φ.metric s) a ρ))) :
    (F.regularPartSpacetime hI hIn hcompat).sliceBall (φ.toRegularPartChart (a, ⟨s, hs⟩))
        (ρ / 2) ⊆
      (fun y : φ.Carrier => φ.toRegularPartChart (y, ⟨s, hs⟩)) ''
        riemannianBallOf (φ.metric s) a ρ := by
  have : Nonempty φ.Carrier := ⟨a⟩
  have hlt : ENNReal.ofReal (ρ / 2) < ENNReal.ofReal ρ :=
    (ENNReal.ofReal_lt_ofReal_iff hρ).2 (half_lt_self hρ)
  intro y hy
  obtain ⟨w, rfl⟩ := SliceManifold.exists_val_eq_of_sliceEDist_lt_top hI hIn hcompat
    (φ.toSliceManifold hs rfl a) (hy.2.trans ENNReal.ofReal_lt_top)
  have hd : riemannianEDistOf (SliceManifold.metric F s φ.dim) (φ.toSliceManifold hs rfl a) w <
      ENNReal.ofReal (ρ / 2) :=
    (SliceManifold.sliceEDist_eq_riemannianEDistOf hI hIn hcompat _ w).symm.trans_lt hy.2
  have hK : IsCompact (riemannianClosedBallOf (φ.metric s) a (ρ / 2)) :=
    hc.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
      fun z hz => subset_closure (lt_of_le_of_lt hz hlt)
  have hcap := PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower (φ.metric s)
    (SliceManifold.metric F s φ.dim) (φ.sliceManifoldPartialDiffeomorph hs rfl) a (half_pos hρ)
    one_pos hK (fun _ _ => mem_univ _) fun z _ v => le_of_eq (by
      rw [coe_sliceManifoldPartialDiffeomorph, inner_sliceMetric_toSliceManifold, one_pow,
        one_mul])
  rw [div_one] at hcap
  obtain ⟨b, hb, hbw⟩ := hcap hd
  refine ⟨b, lt_of_le_of_lt hb hlt, ?_⟩
  rw [← hbw]
  rfl

/-- **Curvature naturality** (lane G2, scout S-DOM): a bound `|Rm| ≤ K` read in one regular chart
`φ`, at relatively interior chart times, at chart points over every point of a set `S` of the
regular part, holds in every chart of the atlas of `R` (`RmBoundedOn`, Definition 9.20). Both
readings are the curvature of the slice metric at the same slice point
(`curvDerivNorm_eq_curvDerivNorm_sliceMetric`). Used for the curvature clause of Definition 9.20
(Theorem 9.21). -/
theorem rmBoundedOn_of_curvDerivNorm_le (φ : F.RegularChart) (S : Set F.regularPart) {K : ℝ}
    (hS : ∀ y ∈ S, ∃ q : φ.Carrier × φ.times, (q.2 : ℝ) ∈ φ.openTimes ∧ φ.toSpaceTime q = y.1 ∧
      curvDerivNorm 0 (φ.metric q.2) q.1 ≤ K) :
    (F.regularPartSpacetime hI hIn hcompat).RmBoundedOn S K := by
  have key : ∀ (ψ : F.RegularChart) (b : ψ.Carrier) (t : ℝ) (htψ : t ∈ ψ.openTimes),
      ψ.toSpaceTime (b, ⟨t, htψ.1⟩) ∈ Subtype.val '' S → curvDerivNorm 0 (ψ.metric t) b ≤ K := by
    rintro ψ b t htψ ⟨y, hyS, hy⟩
    obtain ⟨⟨c, ⟨t', ht'⟩⟩, hqo, hqy, hqK⟩ := hS y hyS
    have hqb := hqy.trans hy
    have htt : t' = t := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hqb
    subst htt
    have hd : ψ.dim = φ.dim := dim_eq_of_toSpaceTime_eq ψ φ htψ.1 ht' hqb.symm
    have hslice : ψ.toSliceManifold htψ hd b = φ.toSliceManifold hqo rfl c :=
      SliceManifold.ext (Subtype.ext hqb.symm)
    rw [ψ.curvDerivNorm_eq_curvDerivNorm_sliceMetric htψ hd, hslice,
      ← φ.curvDerivNorm_eq_curvDerivNorm_sliceMetric hqo rfl]
    exact hqK
  rintro _ ⟨ψ, rfl⟩ p hp
  exact key ψ p.1 p.2.1 p.2.2 ⟨_, hp, rfl⟩

/-- **Volume, one chart piece** (lane G2, scout S-DOM): the volume of the chart ball
`B_{g'_s}(a, r)` of a regular chart at a relatively interior chart time `s` is at most the volume
`|B(φ(a, s), r)|_{g_s}` of the slice ball of `R` (journal Definition 9.20, `sliceVolume`): the
chart ball maps into the slice ball (`sliceEDist_le`) and is one chart piece
(`le_sliceVolume`). Used for the volume clause of Definition 9.20 (Theorem 9.21). -/
theorem volume_riemannianBallOf_le_sliceVolume (φ : F.RegularChart) (a : φ.Carrier) {s : ℝ}
    (hs : s ∈ φ.openTimes) (r : ℝ) :
    riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)
        (riemannianBallOf (φ.metric s) a r) ≤
      (F.regularPartSpacetime hI hIn hcompat).sliceVolume s
        ((F.regularPartSpacetime hI hIn hcompat).sliceBall (φ.toRegularPartChart (a, ⟨s, hs⟩))
          r) := by
  have hU : IsOpen (riemannianBallOf (φ.metric s) a r) :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist _ _) continuous_const
  refine RicciFlowSpacetime.le_sliceVolume (𝓢 := F.regularPartSpacetime hI hIn hcompat)
    (φ := φ.toRegularPartChart) ⟨φ, rfl⟩ hs hU ?_
  rintro _ ⟨y, hy, hs', rfl⟩
  exact ⟨rfl, ((F.regularPartSpacetime hI hIn hcompat).sliceEDist_le
    (φ := φ.toRegularPartChart) ⟨φ, rfl⟩ a y ⟨s, hs'⟩ rfl).trans_lt hy⟩

/-- **The unscathed clause from one chart's bounds** (lane G2, scout S-DOM): if the chart flow of
a regular chart `φ` at `(a, s)` has the bounds of Definition 9.20 at scale `ρ` and the window
`[s - ρ², s + ρ²]` lies in the relatively interior chart times, then `P(φ(a, s); ρ/2)` is
unscathed in `R` (journal Definition 9.6): the slice ball `B(φ(a, s), ρ/2)` lies in the image of
the relatively compact chart ball (capture), and its points survive along chart worldlines over
the window (`survivesTo_chart`). Used for Definition 9.20 (Theorem 9.21). -/
theorem isUnscathed_of_bounds (φ : F.RegularChart) (a : φ.Carrier) {s ρ α : ℝ}
    (hs : s ∈ φ.openTimes) (hρ : 0 < ρ) (hb : (φ.toChartFlow a s).Bounds ρ α)
    (hw : Icc (s - ρ ^ 2) (s + ρ ^ 2) ⊆ φ.openTimes) :
    (F.regularPartSpacetime hI hIn hcompat).IsUnscathed (φ.toRegularPartChart (a, ⟨s, hs⟩))
      (ρ / 2) ((ρ / 2) ^ 2) ((ρ / 2) ^ 2) := by
  have hcap := φ.sliceBall_subset_image_riemannianBallOf hI hIn hcompat a hs hρ
    hb.isCompact_closure
  have hwin : ∀ t ∈ Icc (s - (ρ / 2) ^ 2) (s + (ρ / 2) ^ 2),
      uIcc s t ⊆ Icc (s - ρ ^ 2) (s + ρ ^ 2) := fun t ht =>
    uIcc_subset_Icc (show s ∈ Icc (s - ρ ^ 2) (s + ρ ^ 2) from
      ⟨by nlinarith [sq_nonneg ρ], by nlinarith [sq_nonneg ρ]⟩)
      (show t ∈ Icc (s - ρ ^ 2) (s + ρ ^ 2) from
        ⟨by nlinarith [ht.1, sq_nonneg ρ], by nlinarith [ht.2, sq_nonneg ρ]⟩)
  refine ⟨?_, fun z hz t ht => ?_⟩
  · let f : φ.Carrier → (F.regularPartSpacetime hI hIn hcompat).slice
        ((F.regularPartSpacetime hI hIn hcompat).time (φ.toRegularPartChart (a, ⟨s, hs⟩))) :=
      fun y => ⟨φ.toRegularPartChart (y, ⟨s, hs⟩), rfl⟩
    have hf : Continuous f :=
      (φ.toRegularPartChart.continuous.comp (Continuous.prodMk_left _)).subtype_mk _
    have hK := hb.isCompact_closure.image hf
    refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hcap hz
    exact ⟨y, subset_closure hy, Subtype.ext hyz⟩
  · obtain ⟨y, -, rfl⟩ := hcap hz
    have hseg := hwin t ht.1
    exact (RicciFlowSpacetime.survivesTo_chart (𝓢 := F.regularPartSpacetime hI hIn hcompat)
      ⟨φ, rfl⟩ y hs (hw (hseg right_mem_uIcc)) (hseg.trans hw)).mem_survivalTimes

/-- **The curvature clause from one chart's bounds** (lane G2, scout S-DOM): under the hypotheses
of `isUnscathed_of_bounds`, `|Rm| ≤ (ρ/2)⁻²` on `P(φ(a, s); ρ/2)` in `R` (Definition 9.20):
every point of `P(φ(a, s); ρ/2)` is a chart point `φ(y, t)` with `y ∈ B_{g'_s}(a, ρ)` and
`t ∈ [s - ρ², s + ρ²]` (capture and uniqueness of survival), where the chart bound
`|Rm| ≤ ρ⁻² ≤ (ρ/2)⁻²` holds, and curvature naturality carries it to every chart. Used for
Definition 9.20 (Theorem 9.21). -/
theorem rmBoundedOn_parabolicBall_of_bounds (φ : F.RegularChart) (a : φ.Carrier) {s ρ α : ℝ}
    (hs : s ∈ φ.openTimes) (hρ : 0 < ρ) (hb : (φ.toChartFlow a s).Bounds ρ α)
    (hw : Icc (s - ρ ^ 2) (s + ρ ^ 2) ⊆ φ.openTimes) :
    (F.regularPartSpacetime hI hIn hcompat).RmBoundedOn
      ((F.regularPartSpacetime hI hIn hcompat).parabolicBall (φ.toRegularPartChart (a, ⟨s, hs⟩))
        (ρ / 2)) ((ρ / 2) ^ 2)⁻¹ := by
  have hcap := φ.sliceBall_subset_image_riemannianBallOf hI hIn hcompat a hs hρ
    hb.isCompact_closure
  have hwin : ∀ t ∈ Icc (s - (ρ / 2) ^ 2) (s + (ρ / 2) ^ 2),
      uIcc s t ⊆ Icc (s - ρ ^ 2) (s + ρ ^ 2) := fun t ht =>
    uIcc_subset_Icc (show s ∈ Icc (s - ρ ^ 2) (s + ρ ^ 2) from
      ⟨by nlinarith [sq_nonneg ρ], by nlinarith [sq_nonneg ρ]⟩)
      (show t ∈ Icc (s - ρ ^ 2) (s + ρ ^ 2) from
        ⟨by nlinarith [ht.1, sq_nonneg ρ], by nlinarith [ht.2, sq_nonneg ρ]⟩)
  refine φ.rmBoundedOn_of_curvDerivNorm_le hI hIn hcompat _ fun z hz => ?_
  obtain ⟨y₀, hy₀, t, ht, hsurv⟩ :=
    (F.regularPartSpacetime hI hIn hcompat).mem_parabolicNbhd.1 hz
  obtain ⟨y, hy, rfl⟩ := hcap hy₀
  have hseg := hwin t ht
  have hto : t ∈ φ.openTimes := hw (hseg right_mem_uIcc)
  have hz' := hsurv.unique (RicciFlowSpacetime.survivesTo_chart
    (𝓢 := F.regularPartSpacetime hI hIn hcompat) ⟨φ, rfl⟩ y hs hto (hseg.trans hw))
  subst hz'
  refine ⟨(y, ⟨t, hto.1⟩), hto, rfl, ?_⟩
  have hq : (ρ / 2) ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg ρ]
  exact (hb.curvature t (hseg right_mem_uIcc) y hy).trans (inv_anti₀ (by positivity) hq)

end RegularChart

namespace SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}

section G2

variable (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
  (hcompat : RegularPartsCompatible P)

/-- **Capture** (SliceManifold + DG ball capture; lane G2, statement of scout S-DOM's probe): if
the chart ball `B_{g'_s}(a, ρ)` is relatively compact, the slice ball of `R^o` of radius `ρ/2` at
`φ(a, s)` (Definition 9.20's `B(x_i, r)`) lies in the chart image of that ball. Theorem 9.21,
domain clause. -/
theorem regularSliceBall_subset_image {o : Option ℕ} (φ : (P o).flow.RegularChart)
    (a : φ.Carrier) {s : ℝ} (hs : s ∈ φ.openTimes) {ρ : ℝ} (hρ : 0 < ρ)
    (hc : IsCompact (closure (riemannianBallOf (φ.metric s) a ρ))) :
    regularSliceBall hI hIn hcompat o (φ.toSpaceTime (a, ⟨s, hs.1⟩)) (ρ / 2) ⊆
      (fun y => φ.toSpaceTime (y, ⟨s, hs.1⟩)) '' riemannianBallOf (φ.metric s) a ρ := by
  intro z hz
  have hx : φ.toSpaceTime (a, ⟨s, hs.1⟩) ∈ (P o).flow.regularPart :=
    φ.isRegularPoint (a, ⟨s, hs.1⟩) hs.2
  delta regularSliceBall at hz
  rw [dite_eq_left hx] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨b, hb, rfl⟩ :=
    φ.sliceBall_subset_image_riemannianBallOf (hI o) (hIn o) (hcompat o) a hs hρ hc hy
  exact ⟨b, hb, rfl⟩

/-- **Curvature naturality** (lane G2, statement of scout S-DOM's probe): a bound read in one
regular chart, at relatively interior chart times, holds in every chart of the atlas of `R^o`
(Definition 9.20's `sup |Rm|`; local isometries preserve `curvDerivNorm 0`). Theorem 9.21,
domain clause. -/
theorem rmBoundedOn_of_regularChart {o : Option ℕ} (φ : (P o).flow.RegularChart)
    (S : Set (P o).flow.regularPart) {K : ℝ}
    (hS : ∀ y ∈ S, ∃ q : φ.Carrier × φ.times, (q.2 : ℝ) ∈ φ.openTimes ∧ φ.toSpaceTime q = y.1 ∧
      curvDerivNorm 0 (φ.metric q.2) q.1 ≤ K) :
    (regularSpacetime hI hIn hcompat o).RmBoundedOn S K :=
  φ.rmBoundedOn_of_curvDerivNorm_le (hI o) (hIn o) (hcompat o) S hS

/-- **Volume, one chart piece** (`le_sliceVolume`; lane G2, statement of scout S-DOM's probe): the
chart ball volume is at most the volume of the slice ball of `R^o` of the same radius
(Definition 9.20's `|B(x_i, r)|`). Theorem 9.21, domain clause. -/
theorem volume_ball_le_regularBallVolume {o : Option ℕ} (φ : (P o).flow.RegularChart)
    (a : φ.Carrier) {s : ℝ} (hs : s ∈ φ.openTimes) (r : ℝ) :
    riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)
        (riemannianBallOf (φ.metric s) a r) ≤
      regularBallVolume hI hIn hcompat o (φ.toSpaceTime (a, ⟨s, hs.1⟩)) r := by
  have hx : φ.toSpaceTime (a, ⟨s, hs.1⟩) ∈ (P o).flow.regularPart :=
    φ.isRegularPoint (a, ⟨s, hs.1⟩) hs.2
  rw [regularBallVolume, dite_eq_left hx]
  exact φ.volume_riemannianBallOf_le_sliceVolume (hI o) (hIn o) (hcompat o) a hs r

/-- **G2** (lane G2, statement of scout S-DOM's probe): `ChartFlow.Bounds ρ α` of a regular chart
at `(a, s)`, with the window in the open chart times, give Definition 9.20's clauses at `φ(a, s)`
in `R^o` at scale `ρ/2`, with volume at least `α`: the point is regular, `P(φ(a, s); ρ/2)` is
unscathed, `|Rm| ≤ (ρ/2)⁻²` on it, and `|B(φ(a, s), ρ/2)| ≥ α`. Theorem 9.21, domain clause. -/
theorem regularClauses_of_bounds {o : Option ℕ} (φ : (P o).flow.RegularChart) (a : φ.Carrier)
    {s : ℝ} (hs : s ∈ φ.times) {ρ α : ℝ} (hρ : 0 < ρ) (hb : (φ.toChartFlow a s).Bounds ρ α)
    (hw : Icc (s - ρ ^ 2) (s + ρ ^ 2) ⊆ φ.openTimes) :
    φ.toSpaceTime (a, ⟨s, hs⟩) ∈ (P o).flow.regularPart ∧
      RegularUnscathed hI hIn hcompat o (φ.toSpaceTime (a, ⟨s, hs⟩)) (ρ / 2) ∧
      RegularCurvatureBound hI hIn hcompat o (φ.toSpaceTime (a, ⟨s, hs⟩)) (ρ / 2) ∧
      ENNReal.ofReal α ≤
        regularBallVolume hI hIn hcompat o (φ.toSpaceTime (a, ⟨s, hs⟩)) (ρ / 2) := by
  have hso : s ∈ φ.openTimes :=
    hw ⟨sub_le_self _ (sq_nonneg ρ), le_add_of_nonneg_right (sq_nonneg ρ)⟩
  have hx := φ.isRegularPoint (a, ⟨s, hs⟩) hso.2
  refine ⟨hx, ⟨hx, φ.isUnscathed_of_bounds (hI o) (hIn o) (hcompat o) a hso hρ hb hw⟩,
    ⟨hx, φ.rmBoundedOn_parabolicBall_of_bounds (hI o) (hIn o) (hcompat o) a hso hρ hb hw⟩, ?_⟩
  exact hb.volume.trans (volume_ball_le_regularBallVolume hI hIn hcompat φ a hso (ρ / 2))

end G2

end SmoothConvergence

end Bamler.MetricFlow

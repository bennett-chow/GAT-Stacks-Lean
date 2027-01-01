/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationConstruct
import RicciFlow.Bamler.MetricFlow.Lemma923ChartCarrier
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitTwoSidedAssembly
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitUniformBall

/-!
# UC0: a local flow limit of chart flows with a compact limit ball of uniform radius

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Definition 9.20 and Lemma 9.23 (`Lem_smooth_conv_local`). This file is UC0 of the L7-W plan
(the project notes §1.3, the project notes), the first step towards the
uniform chart clause `UniformChartAt`. It proves no claim of the paper; it is infrastructure.

## The gap

Chart flows with the bounds of Definition 9.20 (`ChartFlow.Bounds r α`) have a local flow limit
(`exists_localFlowLimit_of_chartFlows_all`). Its domain may be arbitrarily small in the limit
metric: a stretched collar satisfies every field of `LocalFlowLimit` (`LocalFlowLimitUniformBall`).
The uniform form of Lemma 9.23 needs, for every subsequence, a compact limit ball about the centre
whose radius depends only on the chart scale `r`.

## The route

UC0 consumes the lead's two-sided stage of IC-95,
`LocalFlowLimitAdapter.exists_twoSided_localFlowLimit` (`LocalFlowLimitTwoSidedAssembly`). The
chart flows restricted to their base balls and shifted in time, `σ ↦ g(σ + t)` on
`B_{g(t)}(y, r)`, are the metric family of `ChartFlowLimit`, and they satisfy every hypothesis of
IC-95 with `Tm = Tp = r²`, `D = r`, `C = r⁻²`, `c = α`, capture radius `r/2`, `a = -r²/3` and
`b = r²/3`:
- `ChartFlow.Bounds.isRicciFlowOn_ballSolution_Ioo`: a smooth Ricci flow on `(-r², r²)`;
- `ChartFlow.riemannianEDistOf_ballSolution_zero_lt`: every point of the base ball is within `r`
  of the centre at time `0` (intrinsically);
- `ChartFlow.Bounds.isCompact_closure_riemannianBallOf_ballSolution_zero`: relatively compact
  balls of radius `< r`;
- `ChartFlow.Bounds.curvDerivNorm_ballSolution_le_of_mem_Ioo`: `|Rm| ≤ r⁻²` everywhere;
- `ChartFlow.Bounds.volume_univ_ballSolution_zero`: total volume `≥ α`.

Its output is re-windowed (`LocalFlowLimit.rewindow`) to the window `(-r², r²/3)` of
`ChartFlowLimit`. The terminal capture radius `r₂/8` (`r₂ = terminalRadius n r`) and the ball
radius `4 √L r` (`L = distortion n`) come from the time distortion on the base ball
(`ChartFlow.Bounds.riemannianEDistOf_ballSolution_zero_le`,
`ChartFlow.Bounds.riemannianEDistOf_ballSolution_terminal_le`). The stage clause is
`LocalFlowLimit.eventually_ball_pullback_subset`.

## Main results

- `exists_chartFlowLimit_twoSided` (dimension `n ≠ 0`) and `exists_chartFlowLimit_twoSided_all`
  (every dimension `n`, including `0`): **UC0.** A local flow limit
  `L : ChartFlowLimit c hr (terminalRadius n r / 8) (4 * (√(distortion n) * r))` such that, at the
  base time `0`:
  * the charts capture the closed `r/2`-ball (`(ballSolution …).base.metric 0`);
  * the closed limit ball of radius `r/4` about the centre is compact;
  * the limit ball of radius `r/3` has compact closure;
  * for all large `k`, the pulled-back ball of radius `r/12` lies in that limit ball.

The radii depend only on `n` and `r`, not on the subsequence. Only the ball radius differs from
`exists_localFlowLimit_of_chartFlows_all`, whose radii are `(r₂/8, 3r₂/2)`. The consumers of a
`ChartFlowLimit` (`ChartFlowLimit.exists_room`, the realization, CP-M, IC-72, CP-B and L6b's
`KernelExtension.heatField_of_isChartRealization`) are generic in the ball radius. The base time
`0` is the time `t(x_∞)` of a realization (`D.limitMetric w = L.limit (w - t(x_∞))`).

## Implementation notes

The limit of IC-95 is elaborated with the instances of a general model space `E`
(`InnerProductSpace.toNormedSpace …`), while `ChartFlowLimit` uses those of
`EuclideanSpace ℝ (Fin n)`. The two are definitionally equal, but instance synthesis on the
domain of the IC-95 limit fails (`IsManifold (𝓡 n) ∞ ↥L.domain`). The re-windowed limit is
therefore obtained **opaquely**, `obtain ⟨L', hL'⟩ : ∃ L' : ChartFlowLimit …, L' = rewindow … :=
⟨_, rfl⟩`, and each clause is transferred by `subst hL'; exact …`. Later reasoning about `L'`
uses only the `EuclideanSpace` instances.

## Labels

P: infrastructure, proved from the stated hypotheses. No C, no K.
-/

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence

universe u

/-! ### The chart flows satisfy the hypotheses of IC-95 -/

section Hypotheses

variable {n : ℕ} (c : ChartFlow.{u} n) {r α : ℝ}

/-- **The shifted base-ball flow is a smooth Ricci flow on `(-r², r²)`**, for a chart flow with
the bounds of Definition 9.20 at scale `r`: the DifferentialGeometry solution
`ballSolution` (`isSolutionOn_ballSolution`) read through the bridge
`isRicciFlowOn_of_isSolutionOn`. -/
theorem ChartFlow.Bounds.isRicciFlowOn_ballSolution_Ioo {c : ChartFlow.{u} n}
    (hb : c.Bounds r α) (hr : 0 < r) :
    IsRicciFlowOn (ballSolution c.metric c.time c.point r (r ^ 2) (pow_pos hr 2)).base.metric
      (Ioo (-(r ^ 2)) (r ^ 2)) :=
  isRicciFlowOn_of_isSolutionOn (isSolutionOn_ballSolution (pow_pos hr 2) hb.isRicciFlowOn)
    isOpen_Ioo ordConnected_Ioo fun _ hσ => hσ

/-- **Every point of the base ball is within `r` of the centre at the base time**, for the
intrinsic distance of the base ball `B_{g(t)}(y, r)` (a curve of length `< r` from `y` stays in
the ball). -/
theorem ChartFlow.riemannianEDistOf_ballSolution_zero_lt (hr : 0 < r)
    (z : baseBall c.metric c.time c.point r) :
    riemannianEDistOf
        ((ballSolution c.metric c.time c.point r (r ^ 2) (pow_pos hr 2)).base.metric 0)
        (baseBallCenter c.metric c.time c.point hr) z < ENNReal.ofReal r := by
  rw [ballSolution_metric_zero hr]
  exact Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset
    (c.metric c.time) (baseBall c.metric c.time c.point r)
    (baseBallCenter c.metric c.time c.point hr) z subset_rfl z.2

/-- **The base-time balls of radius `< r` of the base ball have compact closure.** -/
theorem ChartFlow.Bounds.isCompact_closure_riemannianBallOf_ballSolution_zero
    {c : ChartFlow.{u} n} (hb : c.Bounds r α) (hr : 0 < r) {D' : ℝ} (hD' : D' < r) :
    IsCompact (closure (riemannianBallOf
      ((ballSolution c.metric c.time c.point r (r ^ 2) (pow_pos hr 2)).base.metric 0)
      (baseBallCenter c.metric c.time c.point hr) D')) :=
  (isCompact_closedBall_ballSolution_zero hr hb.isCompact_closure hD').of_isClosed_subset
    isClosed_closure (closure_minimal
      (fun z (hz : riemannianEDistOf _ _ z < _) => (le_of_lt hz : riemannianEDistOf _ _ z ≤ _))
      (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _))

/-- **`|Rm| ≤ r⁻²` everywhere on the base ball over `(-r², r²)`.** -/
theorem ChartFlow.Bounds.curvDerivNorm_ballSolution_le_of_mem_Ioo {c : ChartFlow.{u} n}
    (hb : c.Bounds r α) (hr : 0 < r) {σ : ℝ} (hσ : σ ∈ Ioo (-(r ^ 2)) (r ^ 2))
    (z : baseBall c.metric c.time c.point r) :
    curvDerivNorm 0
      ((ballSolution c.metric c.time c.point r (r ^ 2) (pow_pos hr 2)).base.metric σ) z ≤
        (r ^ 2)⁻¹ :=
  curvDerivNorm_ballSolution_le hr hb.curvature ⟨hσ.1.le, hσ.2.le⟩ z

/-- **The base ball has total volume at least `α` at the base time**: it contains the ball
`B_{g(t)}(y, r/2)` of volume `≥ α`. -/
theorem ChartFlow.Bounds.volume_univ_ballSolution_zero {c : ChartFlow.{u} n}
    (hb : c.Bounds r α) (hr : 0 < r) :
    ENNReal.ofReal α ≤ riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (baseBall c.metric c.time c.point r)
      ((ballSolution c.metric c.time c.point r (r ^ 2) (pow_pos hr 2)).base.metric 0) univ := by
  rw [ballSolution_metric_zero hr]
  let : MeasurableSpace c.Carrier := borel _
  have : BorelSpace c.Carrier := ⟨rfl⟩
  have hpre : (Subtype.val : baseBall c.metric c.time c.point r → c.Carrier) ⁻¹'
      (baseBall c.metric c.time c.point r : Set c.Carrier) = univ :=
    eq_univ_of_forall fun z => z.2
  rw [← hpre, Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    (c.metric c.time) (baseBall c.metric c.time c.point r)
    (baseBall c.metric c.time c.point r).isOpen.measurableSet subset_rfl]
  exact hb.volume.trans (MeasureTheory.measure_mono (riemannianBallOf_mono _ _ (by linarith)))

/-- **Base-time distances are at most `√L` times terminal distances** on the base ball,
`L = distortion n`: `d_{g(0)} ≤ √L · d_{g(r²/3)}` for the shifted flow (`inner_ballSolution_le`). -/
theorem ChartFlow.Bounds.riemannianEDistOf_ballSolution_zero_le {c : ChartFlow.{u} n}
    (hb : c.Bounds r α) (hr : 0 < r) (z : baseBall c.metric c.time c.point r) :
    riemannianEDistOf
        ((ballSolution c.metric c.time c.point r (r ^ 2) (pow_pos hr 2)).base.metric 0)
        (baseBallCenter c.metric c.time c.point hr) z ≤
      ENNReal.ofReal (Real.sqrt (distortion n)) * riemannianEDistOf
        ((ballSolution c.metric c.time c.point r (r ^ 2) (pow_pos hr 2)).base.metric (r ^ 2 / 3))
        (baseBallCenter c.metric c.time c.point hr) z := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hΛ : 0 < distortion n := by linarith [one_le_distortion n]
  refine edistOf_le_of_quad _ _ hΛ (fun x v => ?_) _ z
  have h := (inner_ballSolution_le hr hb.isRicciFlowOn hb.curvature x v).2
  rw [hfin] at h
  exact h

/-- **Terminal distances are at most `√L` times base-time distances** on the base ball,
`L = distortion n`: `d_{g(r²/3)} ≤ √L · d_{g(0)}` for the shifted flow (`inner_ballSolution_le`). -/
theorem ChartFlow.Bounds.riemannianEDistOf_ballSolution_terminal_le {c : ChartFlow.{u} n}
    (hb : c.Bounds r α) (hr : 0 < r) (z : baseBall c.metric c.time c.point r) :
    riemannianEDistOf
        ((ballSolution c.metric c.time c.point r (r ^ 2) (pow_pos hr 2)).base.metric (r ^ 2 / 3))
        (baseBallCenter c.metric c.time c.point hr) z ≤
      ENNReal.ofReal (Real.sqrt (distortion n)) * riemannianEDistOf
        ((ballSolution c.metric c.time c.point r (r ^ 2) (pow_pos hr 2)).base.metric 0)
        (baseBallCenter c.metric c.time c.point hr) z := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hΛ : 0 < distortion n := by linarith [one_le_distortion n]
  refine edistOf_le_of_quad _ _ hΛ (fun x v => ?_) _ z
  have h := (inner_ballSolution_le hr hb.isRicciFlowOn hb.curvature x v).1
  rw [hfin] at h
  exact h

end Hypotheses

/-! ### UC0 -/

/-- **UC0 in dimension `n ≠ 0`, through IC-95.** Chart flows `c i` with the bounds of
Definition 9.20 at scale `r` (volume `α > 0`) have a local flow limit
`L : ChartFlowLimit c hr (terminalRadius n r / 8) (4 * (√(distortion n) * r))` (their base balls
shifted in time, on the window `(-r², r²/3)`) such that, at the base time `0`:
- the charts capture the closed ball of radius `r/2` about the base points;
- the closed ball of `L.limit 0` of radius `r/4` about the centre is compact;
- the ball of `L.limit 0` of radius `r/3` about the centre has compact closure;
- for all large `k`, the ball of `L.pullback k 0` of radius `r/12` (`= r/3/4`) about the centre
  lies in that ball.

The radii depend only on `n` and `r`. The limit is the lead's two-sided stage
`exists_twoSided_localFlowLimit` (IC-95), re-windowed (`LocalFlowLimit.rewindow`). -/
theorem exists_chartFlowLimit_twoSided {n : ℕ} [NeZero n] (c : ℕ → ChartFlow.{u} n) {r α : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hb : ∀ i, (c i).Bounds r α) :
    ∃ L : ChartFlowLimit c hr (terminalRadius n r / 8) (4 * (Real.sqrt (distortion n) * r)),
      (∀ k, riemannianClosedBallOf ((ballSolution (c (L.sub k)).metric (c (L.sub k)).time
          (c (L.sub k)).point r (r ^ 2) (pow_pos hr 2)).base.metric 0)
          (baseBallCenter (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point hr)
          (r / 2) ⊆ Subtype.val '' (L.chart k '' (L.domain : Set L.Q))) ∧
        IsCompact (riemannianClosedBallOf (L.limit 0)
          (⟨L.center, L.center_mem⟩ : L.domain) (r / 4)) ∧
        IsCompact (closure (riemannianBallOf (L.limit 0)
          (⟨L.center, L.center_mem⟩ : L.domain) (r / 3))) ∧
        ∀ᶠ k in atTop, riemannianBallOf (L.pullback k 0) (⟨L.center, L.center_mem⟩ : L.domain)
          (r / 3 / 4) ⊆ riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ (r / 3) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by rw [hfin]; exact NeZero.ne n⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  -- IC-95: the two-sided stage on the window `(2a - b, b)`, `a = -r²/3`, `b = r²/3`
  obtain ⟨R, L, hcap0, hballs⟩ := exists_twoSided_localFlowLimit
    (fun i => (ballSolution (c i).metric (c i).time (c i).point r (r ^ 2) hr2).base.metric)
    (fun i => baseBallCenter (c i).metric (c i).time (c i).point hr)
    (Tm := r ^ 2) (Tp := r ^ 2) (D := r) (C := (r ^ 2)⁻¹) (c := α) (r := r / 2)
    (a := -(r ^ 2 / 3)) (b := r ^ 2 / 3)
    (by linarith) (by linarith) (by positivity) (by linarith)
    (fun i => (hb i).isRicciFlowOn_ballSolution_Ioo hr)
    (fun i z => (c i).riemannianEDistOf_ballSolution_zero_lt hr z)
    (fun i _ hD' => (hb i).isCompact_closure_riemannianBallOf_ballSolution_zero hr hD')
    (fun i _ hσ z => (hb i).curvDerivNorm_ballSolution_le_of_mem_Ioo hr hσ z) hα
    (fun i => (hb i).volume_univ_ballSolution_zero hr) (by positivity) (by linarith)
  have hsΛ := sqrt_distortion_mul_terminalRadius n r
  have hsL1 := one_le_sqrt_distortion n
  -- the terminal capture `r₂/8` from the base capture `r/2`
  have hcap : ∀ k, riemannianClosedBallOf ((ballSolution (c (L.sub k)).metric
      (c (L.sub k)).time (c (L.sub k)).point r (r ^ 2) hr2).base.metric (r ^ 2 / 3))
      (baseBallCenter (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point hr)
      (terminalRadius n r / 8) ⊆ Subtype.val '' (L.chart k '' (L.domain : Set L.Q)) := by
    intro k z hz
    refine hcap0 k ?_
    change riemannianEDistOf _ _ z ≤ ENNReal.ofReal (r / 2)
    calc _ ≤ _ := (hb (L.sub k)).riemannianEDistOf_ballSolution_zero_le hr z
      _ ≤ ENNReal.ofReal (Real.sqrt (distortion n)) *
          ENNReal.ofReal (terminalRadius n r / 8) := by
          gcongr
          exact hz
      _ = ENNReal.ofReal (Real.sqrt (distortion n) * (terminalRadius n r / 8)) :=
          (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
      _ ≤ ENNReal.ofReal (r / 2) := ENNReal.ofReal_le_ofReal (by nlinarith)
  -- the image lies in the terminal ball of radius `√L r`
  have himg : ∀ k, Subtype.val '' (L.chart k '' closure (L.domain : Set L.Q)) ⊆
      riemannianClosedBallOf ((ballSolution (c (L.sub k)).metric (c (L.sub k)).time
        (c (L.sub k)).point r (r ^ 2) hr2).base.metric (r ^ 2 / 3))
        (baseBallCenter (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point hr)
        (4 * (Real.sqrt (distortion n) * r) / 4) := by
    intro k
    rintro _ ⟨w, -, rfl⟩
    change riemannianEDistOf _ _ w.val ≤ _
    calc _ ≤ _ := (hb (L.sub k)).riemannianEDistOf_ballSolution_terminal_le hr w.val
      _ ≤ ENNReal.ofReal (Real.sqrt (distortion n)) * ENNReal.ofReal r := by
          gcongr
          exact ((c (L.sub k)).riemannianEDistOf_ballSolution_zero_lt hr w.val).le
      _ = ENNReal.ofReal (4 * (Real.sqrt (distortion n) * r) / 4) := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
          congr 1
          ring
  have hmid : (-(r ^ 2) + r ^ 2 / 3) / 2 = (2 * -(r ^ 2 / 3) - r ^ 2 / 3 + r ^ 2 / 3) / 2 := by
    ring
  -- the re-windowed limit, obtained opaquely (the IC-95 limit carries the instances of a
  -- general model space; see the implementation notes)
  obtain ⟨L', hL'⟩ : ∃ L' : ChartFlowLimit c hr (terminalRadius n r / 8)
      (4 * (Real.sqrt (distortion n) * r)),
      L' = L.rewindow (neg_lt_div_three hr2) hmid hcap himg := ⟨_, rfl⟩
  have hcap' : ∀ k, riemannianClosedBallOf ((ballSolution (c (L'.sub k)).metric
      (c (L'.sub k)).time (c (L'.sub k)).point r (r ^ 2) hr2).base.metric 0)
      (baseBallCenter (c (L'.sub k)).metric (c (L'.sub k)).time (c (L'.sub k)).point hr)
      (r / 2) ⊆ Subtype.val '' (L'.chart k '' (L'.domain : Set L'.Q)) := by
    subst hL'
    exact hcap0
  have hb' : IsCompact (closure (riemannianBallOf (L'.limit 0)
      (⟨L'.center, L'.center_mem⟩ : L'.domain) (r / 3))) := by
    subst hL'
    exact (hballs (r / 3) (by linarith)).1
  refine ⟨L', hcap', ?_, hb', L'.eventually_ball_pullback_subset ⟨by nlinarith, by positivity⟩
    (by positivity) hb'⟩
  -- the closed `r/4`-ball lies in the compact closure of the `r/3`-ball
  refine hb'.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
    fun z hz => subset_closure ?_
  exact lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))

/-- **UC0 in every dimension `n` ("all": no hypothesis `n ≠ 0`).** The conclusion of
`exists_chartFlowLimit_twoSided` for chart flows of any dimension: for `n ≥ 1` it is
`exists_chartFlowLimit_twoSided`; for `n = 0` it is the static point
(`LocalFlowLimit.staticPoint`), where every clause holds because the model space `ℝ⁰` and the
connected components of the base points are single points. -/
theorem exists_chartFlowLimit_twoSided_all {n : ℕ} (c : ℕ → ChartFlow.{u} n) {r α : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hb : ∀ i, (c i).Bounds r α) :
    ∃ L : ChartFlowLimit c hr (terminalRadius n r / 8) (4 * (Real.sqrt (distortion n) * r)),
      (∀ k, riemannianClosedBallOf ((ballSolution (c (L.sub k)).metric (c (L.sub k)).time
          (c (L.sub k)).point r (r ^ 2) (pow_pos hr 2)).base.metric 0)
          (baseBallCenter (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point hr)
          (r / 2) ⊆ Subtype.val '' (L.chart k '' (L.domain : Set L.Q))) ∧
        IsCompact (riemannianClosedBallOf (L.limit 0)
          (⟨L.center, L.center_mem⟩ : L.domain) (r / 4)) ∧
        IsCompact (closure (riemannianBallOf (L.limit 0)
          (⟨L.center, L.center_mem⟩ : L.domain) (r / 3))) ∧
        ∀ᶠ k in atTop, riemannianBallOf (L.pullback k 0) (⟨L.center, L.center_mem⟩ : L.domain)
          (r / 3 / 4) ⊆ riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ (r / 3) := by
  rcases n with _ | n
  · have := subsingleton_euclideanSpace_of_eq_zero (n := 0) rfl
    refine ⟨LocalFlowLimit.staticPoint _ _ _ _ _, fun k z hz => ?_,
      Set.Subsingleton.isCompact fun a _ b _ =>
        Subtype.ext (@Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) this a.val b.val),
      Set.Subsingleton.isCompact fun a _ b _ =>
        Subtype.ext (@Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) this a.val b.val),
      Eventually.of_forall fun k z _ => ?_⟩
    · have hz' := mem_connectedComponentOpen_of_mem_closedBall _ _ hz
      have h := subsingleton_connectedComponentOpen_of_subsingleton
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))
        (baseBallCenter (c k).metric (c k).time (c k).point hr)
      exact ⟨⟨z, hz'⟩, ⟨(0 : EuclideanSpace ℝ (Fin 0)), mem_univ _, @Subsingleton.elim _ h _ _⟩,
        rfl⟩
    · change riemannianEDistOf _ _ z < _
      convert (riemannianEDistOf_self _ z).trans_lt
        (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < r / 3)) using 2
      exact Subtype.ext (@Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) this _ _)
  · exact exists_chartFlowLimit_twoSided c hr hα hb

end Bamler.MetricFlow.SmoothConvergence

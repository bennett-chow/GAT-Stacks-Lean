/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923RStarModulus
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformLimit
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolic
import DifferentialGeometry.Geometry.Metric.Distance.Neighborhood

/-!
# Lemma U: a uniform density modulus at the base point of a chart flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Lemma 9.23, the `r_*(α)` clause (TeX `synthflow31-arxiv-2.tex` l.5465–5476) and Claim 9.23.2
(`Cl_inf_vp_positive`, l.5540–5592). The `r_*(α)` lane, checkpoint RS-B.

The margin form of the `r_*(α)` clause needs a stage mass fixed by `α` (RS-C, proof repair M9 in
`Lemma923RStarMass`: the printed Claim 9.23.2 bounds the mass by a quantity of `X^∞` and uses `α`
only in its last step, "by standard parabolic derivative estimates", l.5590). Lemma U is the
route that gives this mass a ball of radius fixed by `(n, r, αv, a)`; it does not formalize a step
the paper carries out. `ChartFlow.DensityModulus n hr αv a c₀` (`Lemma923RStarModulus`) says that
`c₀` is such a radius:
for chart flows with `ChartFlow.Bounds r αv` and nonnegative solutions `u` of the conjugate heat
equation on the base ball over the convergence window `(-r²/3, r²/3)` with slice mass at most `1`
(the format of `Lemma923Map.chartFlowDensity_spec`), `u(0, centre) ≥ a` gives `u(0, ·) ≥ a/2` on
the `g(0)`-ball of radius `c₀` about the centre.

## Main results

- `ChartFlow.exists_densityModulus`: **Lemma U.** For `r, αv, a > 0` and every dimension `n`
  (including `0`), a density modulus `c₀ > 0` exists.
- `ChartFlow.densityRadius`: the radius of Lemma U as a named function of `(n, r, αv, a)`, `1` off
  its domain.
- `ChartFlow.densityRadius_pos`, `ChartFlow.densityModulus_densityRadius`: it is positive, and it is
  a density modulus.

## Proof

In dimension `0` every radius works: a point of the base ball at finite distance from the centre
lies in the connected component of the centre, and that component is a single point.

In dimension `n ≥ 1` the proof is by contradiction. If no radius works, there are chart flows
`c j` with the bounds, densities `u j` in the format, and points `x j` with
`d_{g_j(0)}(centre, x j) < 1/(j + 1)`, `u_j(0, centre) ≥ a` and `u_j(0, x j) < a/2`.
- UC0 (`exists_chartFlowLimit_twoSided`) gives a local flow limit `L` of the chart flows on the
  window `(-r², r²/3)`, with a limit ball of radius `r/3` at time `0` of compact closure.
- IC-45 (`LocalFlowLimit.exists_density_smooth_limit_of_total_mass`) gives a further subsequence
  along which the pulled-back densities converge locally uniformly on `(-r²/3, r²/3) × domain` to
  a smooth `v`. Time `0` is interior to the window.
- The bad points lift into the domain at time `0` (`exists_lift`): the chart ball of radius
  `captureRadius n r r₁` about the base point at the base time lies in the image of the domain
  (`ChartFlowLimit.exists_domainMap_eq_of_riemannianEDistOf_lt`), and chart balls with room lift
  isometrically (`ChartFlowLimit.riemannianEDistOf_pullback_eq`). The base-ball distance at time
  `0` dominates the chart distance (`riemannianEDistOf_le_restrictOpen`).
- The lifts converge to the centre (`tendsto_of_pullback`): small pulled-back balls lie in small
  limit balls (`LocalFlowLimit.eventually_ball_pullback_subset`), and limit balls form a
  neighbourhood basis (`exists_riemannianBallOf_subset_of_mem_nhds`).
- Locally uniform convergence and continuity of `v` at `(0, centre)` give
  `a ≤ v(0, centre) ≤ a/2`, which contradicts `a > 0`.

## Route

- Lemma U belongs to the route of the margin form (RS-C, proof repair M9 in `Lemma923RStarMass`;
  Claim 9.23.2 uses `α` only in its last step, l.5590). It is proved by compactness of the chart
  flows and of their densities, not by Lemma 9.15(a) (formalized only for `n ≥ 2`): the radius
  depends only on `(n, r, αv, a)`, uses only the slice-mass bound `1` and the forward room `r²/3`
  of the chart window, and holds in every dimension. It is not explicit.

## Labels

`exists_densityModulus`, `densityRadius_pos` and `densityModulus_densityRadius` are **P**.
`densityRadius` is **D**. The private lemmas are **P**.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u

namespace Bamler.MetricFlow.SmoothConvergence.ChartFlow

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-! ### Dimension zero -/

/-- In dimension `0` every radius is a density modulus: a point at finite distance from the centre
lies in the connected component of the centre, which is a single point. -/
private theorem densityModulus_zero {r : ℝ} (hr : 0 < r) (αv : ℝ) {a : ℝ} (ha : 0 < a)
    (c₀ : ℝ) : DensityModulus.{u} 0 hr αv a c₀ := by
  intro cf _ u _ _ _ _ hca x hx
  have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := subsingleton_euclideanSpace_of_eq_zero rfl
  have hx' := mem_connectedComponentOpen_of_mem_closedBall _ _
    (show x ∈ riemannianClosedBallOf _ _ c₀ from hx.le)
  have hc' := mem_connectedComponentOpen_of_mem_closedBall
    ((ballSolution cf.metric cf.time cf.point r (r ^ 2) (pow_pos hr 2)).base.metric 0)
    (baseBallCenter cf.metric cf.time cf.point hr) (ρ := 0)
    (show _ ∈ riemannianClosedBallOf _ _ 0 by
      change riemannianEDistOf _ _ _ ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le)
  have hsub := subsingleton_connectedComponentOpen_of_subsingleton
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (baseBallCenter cf.metric cf.time cf.point hr)
  have hxc : x = baseBallCenter cf.metric cf.time cf.point hr :=
    congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨x, hx'⟩ ⟨_, hc'⟩)
  rw [hxc]
  linarith

/-! ### Lifting points of the base ball into the limit domain -/

variable {n : ℕ} {c : ℕ → ChartFlow.{u} n} {r α r₁ R₁ : ℝ} {hr : 0 < r}

/-- **Lifting at the base time.** For a local flow limit of chart flows with the bounds of
Definition 9.20 and capture radius `r₁ > 0`, a point of the `k`-th base ball within
`δ ≤ captureRadius n r r₁ / 3` of the centre for the base-ball metric at time `0` is the image of a
point `q` of the limit domain within `δ` of the centre for the pulled-back metric at time `0`. -/
private theorem exists_lift (hb : ∀ i, (c i).Bounds r α) (L : ChartFlowLimit c hr r₁ R₁)
    (hr₁ : 0 < r₁) (k : ℕ) {δ : ℝ} (hδ : δ ≤ captureRadius n r r₁ / 3)
    {x : baseBall (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point r}
    (hx : riemannianEDistOf ((ballSolution (c (L.sub k)).metric (c (L.sub k)).time
        (c (L.sub k)).point r (r ^ 2) (pow_pos hr 2)).base.metric 0)
        (baseBallCenter (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point hr) x <
        ENNReal.ofReal δ) :
    ∃ q : L.domain, L.domainMap k q = x ∧
      riemannianEDistOf (L.pullback k 0) ⟨L.center, L.center_mem⟩ q < ENNReal.ofReal δ := by
  have hε := captureRadius_pos n hr hr₁
  -- the chart distance at the base time is at most the base-ball distance
  have hxc : riemannianEDistOf ((c (L.sub k)).metric (c (L.sub k)).time)
      (L.domainMap k ⟨L.center, L.center_mem⟩ : (c (L.sub k)).Carrier) x.val <
        ENNReal.ofReal δ := by
    rw [Lemma923Map.domainMap_center]
    rw [ballSolution_metric_zero hr] at hx
    exact (riemannianEDistOf_le_restrictOpen _ _
      (baseBallCenter (c (L.sub k)).metric (c (L.sub k)).time (c (L.sub k)).point hr) x).trans_lt
      hx
  -- the chart ball of radius `captureRadius` lies in the image of the domain
  have h3 : 3 * (captureRadius n r r₁ / 3) = captureRadius n r r₁ := by ring
  have hroom : riemannianBallOf ((c (L.sub k)).metric (c (L.sub k)).time)
      (L.domainMap k ⟨L.center, L.center_mem⟩) (3 * (captureRadius n r r₁ / 3)) ⊆
        range (fun q => (L.domainMap k q : (c (L.sub k)).Carrier)) := by
    intro z hz
    rw [h3] at hz
    change riemannianEDistOf _ _ z < _ at hz
    rw [Lemma923Map.domainMap_center] at hz
    obtain ⟨q, hq⟩ := ChartFlowLimit.exists_domainMap_eq_of_riemannianEDistOf_lt hb L k
      ⟨sub_le_self _ (sq_nonneg r), le_add_of_nonneg_right (sq_nonneg r)⟩ hz
    exact ⟨q, hq⟩
  obtain ⟨q, hq, hd⟩ := ChartFlowLimit.riemannianEDistOf_pullback_eq L k (by positivity) _ hroom
    (hxc.trans_le (ENNReal.ofReal_le_ofReal hδ))
  refine ⟨q, Subtype.ext hq, ?_⟩
  rw [sub_self] at hd
  rw [hd]
  exact hxc

/-- **Lifts converge to the centre.** For a local flow limit of chart flows whose limit ball of
radius `ρ₀ > 0` at time `0` has compact closure, points of the domain whose pulled-back distance
at time `0` from the centre tends to `0` converge to the centre. -/
private theorem tendsto_of_pullback (L : ChartFlowLimit c hr r₁ R₁) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hK : IsCompact (closure (riemannianBallOf (L.limit 0)
      (⟨L.center, L.center_mem⟩ : L.domain) ρ₀)))
    {q : ℕ → L.domain}
    (hq : ∀ ε, 0 < ε → ∀ᶠ k in atTop,
      riemannianEDistOf (L.pullback k 0) ⟨L.center, L.center_mem⟩ (q k) < ENNReal.ofReal ε) :
    Tendsto q atTop (𝓝 ⟨L.center, L.center_mem⟩) := by
  refine fun U hU => Filter.mem_map.2 ?_
  obtain ⟨ε, hε, hsub⟩ := exists_riemannianBallOf_subset_of_mem_nhds (L.limit 0) _ hU
  have hε' : 0 < min ε ρ₀ := lt_min hε hρ₀
  have hK' : IsCompact (closure (riemannianBallOf (L.limit 0)
      (⟨L.center, L.center_mem⟩ : L.domain) (min ε ρ₀))) :=
    hK.of_isClosed_subset isClosed_closure
      (closure_mono (riemannianBallOf_mono _ _ (min_le_right _ _)))
  have h0 : (0 : ℝ) ∈ Icc ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) :=
    ⟨by nlinarith [sq_nonneg r], by positivity⟩
  filter_upwards [L.eventually_ball_pullback_subset h0 hε' hK',
    hq _ (by positivity : 0 < min ε ρ₀ / 4)] with k hk hqk
  exact hsub (riemannianBallOf_mono _ _ (min_le_left _ _) (hk hqk))

/-! ### Lemma U -/

/-- **Lemma U: a uniform density modulus at the base point of a chart flow** (the route of the
margin form, M9; not a step of Claim 9.23.2: see the module docstring). For `r, αv, a > 0` and
every dimension `n` there is `c₀ > 0` such that, for every chart flow with the bounds of
Definition 9.20 at `(r, αv)` and every smooth nonnegative solution
`u` of the conjugate heat equation on the base ball over the window `(-r²/3, r²/3)` with slice
mass at most `1`, `u(0, centre) ≥ a` gives `u(0, x) ≥ a/2` for every `x` within `c₀` of the
centre at time `0` (`DensityModulus`). The proof is by contradiction through a local flow limit
(UC0) and a density limit (IC-45); see the module docstring. -/
theorem exists_densityModulus (n : ℕ) {r αv a : ℝ} (hr : 0 < r) (hαv : 0 < αv) (ha : 0 < a) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ DensityModulus.{u} n hr αv a c₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, densityModulus_zero hr αv ha 1⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
  by_contra hcon
  have hbad : ∀ j : ℕ, ¬ DensityModulus.{u} n hr αv a (1 / ((j : ℝ) + 1)) :=
    fun j hj => hcon ⟨_, by positivity, hj⟩
  simp only [DensityModulus, not_forall, not_le] at hbad
  choose c hb u hu hd hnn hm hca x hx hxa using hbad
  -- UC0: a local flow limit with a compact limit ball at time `0`
  obtain ⟨L, -, -, hK, -⟩ := exists_chartFlowLimit_twoSided c hr hαv hb
  -- IC-45: a locally uniform limit of the pulled-back densities
  obtain ⟨φ, v, hφ, hvs, hvl, -⟩ := L.exists_density_smooth_limit_of_total_mass
    (ChartFlowLimit.isSolutionOn_toSolutionOn hb L) (ChartFlowLimit.Icc_window_subset_carrier r)
    (ChartFlowLimit.Ioo_window_subset_regular r) u zero_le_one (fun k => hu (L.sub k))
    (fun k => hd (L.sub k)) (fun k => hnn (L.sub k)) (fun k => hm (L.sub k))
  -- the lifts of the bad points
  have hr₁ : 0 < terminalRadius n r / 8 := by
    have := terminalRadius_pos n hr
    positivity
  have hδ0 : 0 < captureRadius n r (terminalRadius n r / 8) / 3 := by
    have := captureRadius_pos n hr hr₁
    positivity
  have hlift : ∀ k, ∃ q : L.domain,
      1 / ((L.sub k : ℝ) + 1) ≤ captureRadius n r (terminalRadius n r / 8) / 3 →
        L.domainMap k q = x (L.sub k) ∧
          riemannianEDistOf (L.pullback k 0) ⟨L.center, L.center_mem⟩ q <
            ENNReal.ofReal (1 / ((L.sub k : ℝ) + 1)) := by
    intro k
    by_cases hk : 1 / ((L.sub k : ℝ) + 1) ≤ captureRadius n r (terminalRadius n r / 8) / 3
    · obtain ⟨q, hq⟩ := exists_lift hb L hr₁ k hk (hx (L.sub k))
      exact ⟨q, fun _ => hq⟩
    · exact ⟨⟨L.center, L.center_mem⟩, fun h => absurd h hk⟩
  choose q hq using hlift
  have hsmall : ∀ ε, 0 < ε → ∀ᶠ k in atTop, 1 / ((L.sub k : ℝ) + 1) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with k hk
    have hNk : (N : ℝ) ≤ L.sub k := by exact_mod_cast hk.trans (L.strictMono_sub.id_le k)
    calc 1 / ((L.sub k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      _ < ε := hN
  have hgood : ∀ᶠ k in atTop,
      1 / ((L.sub k : ℝ) + 1) ≤ captureRadius n r (terminalRadius n r / 8) / 3 :=
    (hsmall _ hδ0).mono fun k hk => hk.le
  have hqt : Tendsto q atTop (𝓝 ⟨L.center, L.center_mem⟩) := by
    refine tendsto_of_pullback L (by positivity : (0 : ℝ) < r / 3) hK fun ε hε => ?_
    filter_upwards [hgood, hsmall ε hε] with k hk hkε
    exact (hq k hk).2.trans ((ENNReal.ofReal_lt_ofReal_iff hε).2 hkε)
  -- the limit at `(0, centre)`
  have h0 : (0 : ℝ) ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) :=
    ⟨by nlinarith [pow_pos hr 2], by positivity⟩
  have hz₀ : ((0 : ℝ), L.center) ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ
      (L.domain : Set L.Q) := ⟨h0, L.center_mem⟩
  have hg : Tendsto (fun m => ((0 : ℝ), ((q (φ m) : L.domain) : L.Q))) atTop
      (𝓝[Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ (L.domain : Set L.Q)]
        ((0 : ℝ), L.center)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ⟨h0, (q (φ m)).2⟩⟩
    exact tendsto_const_nhds.prodMk_nhds
      ((continuous_subtype_val.tendsto _).comp (hqt.comp hφ.tendsto_atTop))
  have hlim₁ := hvl.tendsto_comp (hvs.continuousOn.continuousWithinAt hz₀) hz₀ hg
  have hlim₂ := hvl.tendsto_at hz₀
  have hle : v ((0 : ℝ), L.center) ≤ a / 2 := by
    refine le_of_tendsto hlim₁ ?_
    filter_upwards [hφ.tendsto_atTop.eventually hgood] with m hm
    change u (L.sub (φ m)) 0 (L.domainMap (φ m) (q (φ m))) ≤ a / 2
    rw [(hq (φ m) hm).1]
    exact (hxa _).le
  have hge : a ≤ v ((0 : ℝ), L.center) := by
    refine ge_of_tendsto hlim₂ (Eventually.of_forall fun m => ?_)
    rw [LocalFlowLimit.pullbackFun_apply, L.chart_center]
    exact hca _
  linarith

/-- **The radius of Lemma U** as a named function of `(n, r, αv, a)`: a density modulus chosen by
`exists_densityModulus` when `r, αv, a > 0`, and `1` otherwise. -/
def densityRadius (n : ℕ) (r αv a : ℝ) : ℝ :=
  if h : 0 < r ∧ 0 < αv ∧ 0 < a then
    Classical.choose (exists_densityModulus.{u} n h.1 h.2.1 h.2.2)
  else 1

/-- The radius of Lemma U is positive. -/
theorem densityRadius_pos (n : ℕ) (r αv a : ℝ) : 0 < densityRadius.{u} n r αv a := by
  unfold densityRadius
  split_ifs with h
  · exact (Classical.choose_spec (exists_densityModulus.{u} n h.1 h.2.1 h.2.2)).1
  · exact one_pos

/-- **The radius of Lemma U is a density modulus**: for `r, αv, a > 0`,
`DensityModulus n hr αv a (densityRadius n r αv a)`. -/
theorem densityModulus_densityRadius (n : ℕ) {r αv a : ℝ} (hr : 0 < r) (hαv : 0 < αv)
    (ha : 0 < a) : DensityModulus.{u} n hr αv a (densityRadius.{u} n r αv a) := by
  unfold densityRadius
  split_ifs with h
  · exact (Classical.choose_spec (exists_densityModulus.{u} n h.1 h.2.1 h.2.2)).2
  · exact absurd ⟨hr, hαv, ha⟩ h

end Bamler.MetricFlow.SmoothConvergence.ChartFlow

end

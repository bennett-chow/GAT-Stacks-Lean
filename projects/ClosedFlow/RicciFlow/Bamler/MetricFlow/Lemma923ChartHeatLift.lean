/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartHeatLimit
import RicciFlow.Bamler.MetricFlow.Lemma923MapStageDensityHyp

/-!
# Claim 9.23.8(b) for chart realizations: the chart heat lifts

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23: Claim 9.23.4(d) (`Cl_chi_infty_basic_prop`, arXiv v2
`synthflow31-arxiv-2.tex`, l.5642, proof l.5663–5680) and Claim 9.23.8(b) (`Cl_chi_chart`,
l.5918, proof l.5923). Lane L6b, checkpoint CP-H2: the lifts `u_{i,t}` of l.5668 for a chart
realization (`Realization.IsChartRealization`, CP-M-a), hence the frozen field
`KernelExtension.HeatField` (Definition 9.11(4) for `φ_∞`) for every kernel extension of every
limit map of a chart realization.

## The chart heat lifts

For a datum `G` on `Z_{t*}`, the heat flow from `t*` of `G` on `X^{φ₀ i}` (`spaceTimeHeat`) is
read in the regular chart `ψ_i` (`RegularChart.chartValue`) and on the base ball through `uncast`
(`ChartFlow.ballFun`): `u_i(σ, x) = H_{φ₀ i}(ψ_i(x, σ + t_i))` (`chartFlowHeat`). On the finitely
many indices whose chart window does not reach back to `t*` before the slab start `t₀`
(`t* - t_i ≥ t₀`) the lift is set to `0`. On a good index, Definition 9.11(4) for the chart `ψ_i`
(`RegularChart.heat`) on the left-open interval `(t*, t_i + r²)`, where `H_{φ₀ i}` is a bounded
heat flow (`spaceTimeHeat_heatFlow`), gives the classical heat equation of `ψ_i`'s metric; it is
transported to the base ball (`ChartFlow.ballFun_heat_spec`, via `laplacian_restrictOpen`).

The lift identity of `Realization.IsHeatLift` holds at the chart triple
`(φ₀ (L.sub k), ψ (L.sub k), L.toChart k)` (`heatLiftAt_chart`, with the time given by an
equation to avoid unfolding chart terms) and is transported to `D` by one rewrite along
`IsChartRealization.chartTriple_eq`.

## Main definitions

* `Lemma923Map.chartFlowHeat`: the chart heat lifts.
* `Lemma923Map.HeatLiftAt`: the lift identity at one chart triple.

## Main results

* `RegularChart.chartValue_of_eq`, `RegularChart.abs_chartValue_le`: chart values at a time
  given by an equation, and their bound.
* `ChartFlow.hasDerivAt_ballFun_of_heat`, `ChartFlow.ballFun_heat_spec`: the heat equation of a
  chart flow, read on the base ball, is the heat equation of the base-ball flow `ballSolution`.
* `Lemma923Map.chartFlowHeat_spec`: the binders of IC-45 for the chart heat lifts, per index.
* `Lemma923Map.Realization.IsChartRealization.isHeatLift`,
  `Lemma923Map.Realization.IsChartRealization.heatLiftProvider`: a chart realization provides
  heat-flow lifts.
* `Lemma923Map.KernelExtension.heatField_of_isChartRealization`: **Claim 9.23.8(b)** for chart
  realizations, the frozen `KernelExtension.HeatField`.

## Labels

* `KernelExtension.heatField_of_isChartRealization` (Claim 9.23.8(b), Definition 9.11(4) for
  `φ_∞` on `M'` in the repository's encoding: `IsHeatOn` on compact subintervals) is **C given
  `IsChartRealization`, `hb`, `hwk`**, on the inherited statement-level grounds only: the
  corrected domain through `X` (Claims 9.23.5 and 9.23.7: the realization's window `(lo, hi)` for
  `I'`, `M' = D.space`) and `MassPos` through `Φ`. `hb` (the bounds of Definition 9.20) is used
  only through `(hb _).isRicciFlowOn`, for IC-45's `hS`; `hwk` (the chart windows) only for the
  lifts. CP-M-c's `Witness.exists_chartRealization_massPos` discharges all three hypotheses and
  `MassPos` (`Lemma923ChartHeatWitnessExamples`). The lifts `chartFlowHeat`, zero on finitely many
  indices, are a construction detail (a proof route), not a ground. Wording per R-AIR12 F1.
* `chartFlowHeat` and its specification, the lift identity and the provider are **P**;
  `HeatLiftAt` is a new predicate (D).
* There is no new K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

universe u v

/-! ### Chart values -/

namespace Bamler.MetricFlow.RegularChart

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **The chart representation at a time given by an equation** (so that chart terms are never
rewritten in place; the time is substituted). -/
theorem chartValue_of_eq (φ : F.RegularChart) (f : F.SpaceTime → ℝ) {σ w : ℝ} (h : σ = w)
    (hw : w ∈ φ.times) (q : φ.Carrier) :
    φ.chartValue f σ q = f (φ.toSpaceTime (q, ⟨w, hw⟩)) := by
  subst h
  exact φ.chartValue_of_mem f hw q

/-- **The chart representation of a bounded function is bounded** by the same bound. -/
theorem abs_chartValue_le (φ : F.RegularChart) {f : F.SpaceTime → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ z, |f z| ≤ B) (s : ℝ) (q : φ.Carrier) : |φ.chartValue f s q| ≤ B := by
  unfold chartValue
  split_ifs
  · exact hf _
  · simpa using hB

end Bamler.MetricFlow.RegularChart

/-! ### The heat equation of a chart flow, read on the base ball -/

namespace Bamler.MetricFlow.SmoothConvergence.ChartFlow

variable {d n : ℕ}

/-- **The heat equation passes to the base ball**: if `v` solves `∂_t v = Δ_{g(t)} v` at
`(σ + t₀, x)` with a smooth slice, then `ballFun` solves `∂_σ u = Δ_{g_B(σ)} u` at `(σ, x)` for
the metric `g_B(σ)` of the restricted shifted flow `ballSolution` (the base ball is open in the
chart; `laplacian_restrictOpen`). -/
theorem hasDerivAt_ballFun_of_heat (c : ChartFlow.{u} d) (h : d = n) {r : ℝ} (hr : 0 < r)
    {v : ℝ → c.Carrier → ℝ} {σ : ℝ}
    (x : baseBall (c.castDim h).metric (c.castDim h).time (c.castDim h).point r)
    (hsl : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (v (σ + c.time)))
    (hd : HasDerivAt (fun s => v s (c.uncast h x.val))
      (laplacian (LeviCivita (c.metric (σ + c.time))) (c.metric (σ + c.time)) (v (σ + c.time))
        (c.uncast h x.val)) (σ + c.time)) :
    HasDerivAt (fun σ' => c.ballFun h r v σ' x)
      (laplacian (LeviCivita ((ballSolution (c.castDim h).metric (c.castDim h).time
          (c.castDim h).point r (r ^ 2) (pow_pos hr 2)).base.metric σ))
        ((ballSolution (c.castDim h).metric (c.castDim h).time (c.castDim h).point r (r ^ 2)
          (pow_pos hr 2)).base.metric σ) (c.ballFun h r v σ) x) σ := by
  subst h
  rw [ballSolution_metric]
  have e1 := laplacian_restrictOpen (c.metric (σ + c.time))
    (baseBall c.metric c.time c.point r) (v (σ + c.time)) hsl x
  exact (hd.comp_add_const σ c.time).congr_deriv e1.symm

/-- **IC-45's binders for a classical heat solution of a chart flow, read on the base ball**: if
`v` solves the heat equation of `c.metric` classically on every `[c₁, d₁] ⊆ (α, β)` and
`(a + t₀, b + t₀) ⊆ (α, β)`, then `ballFun` is smooth on `(a, b) × B` and solves the heat equation
of the base-ball flow there. -/
theorem ballFun_heat_spec (c : ChartFlow.{u} d) (h : d = n) {r : ℝ} (hr : 0 < r)
    {v : ℝ → c.Carrier → ℝ} {α β a b : ℝ} (hα : α ≤ a + c.time) (hβ : b + c.time ≤ β)
    (hv : ∀ c₁ d₁ (hcd : c₁ ≤ d₁), α < c₁ → d₁ < β →
      IsHeatOn (RealTimeInterval.closed c₁ d₁ hcd) (leviCivitaFamily c.metric) v) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (c.ballFun h r v)) (Ioo a b ×ˢ univ) ∧
      ∀ σ ∈ Ioo a b, ∀ x, HasDerivAt (fun σ' => c.ballFun h r v σ' x)
        (laplacian (LeviCivita ((ballSolution (c.castDim h).metric (c.castDim h).time
            (c.castDim h).point r (r ^ 2) (pow_pos hr 2)).base.metric σ))
          ((ballSolution (c.castDim h).metric (c.castDim h).time (c.castDim h).point r (r ^ 2)
            (pow_pos hr 2)).base.metric σ) (c.ballFun h r v σ) x) σ := by
  obtain ⟨hsm, hpde⟩ := contMDiffOn_hasDerivAt_of_isHeatOn c.metric v hv
  refine ⟨contMDiffOn_ballFun c h r (hsm.mono (prod_mono (Ioo_subset_Ioo hα hβ) subset_rfl)),
    fun σ hσ x => ?_⟩
  have hs : σ + c.time ∈ Ioo α β := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  exact hasDerivAt_ballFun_of_heat c h hr x
    ((hv _ _ le_rfl hs.1 hs.2).sliceSmooth _ ⟨le_rfl, le_rfl⟩) (hpde _ hs _)

end Bamler.MetricFlow.SmoothConvergence.ChartFlow

/-! ### The chart heat lifts -/

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {rc : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier}

/-- **The chart heat lifts** (the lifts `u_{i,t}` of l.5668): `u_i(σ, x) = H(ψ_i(x, σ + t_i))`,
`H` the space-time heat flow from `t*` of `G` on `X^{φ₀ i}` (`spaceTimeHeat`, pair-indexed), read
in the chart `ψ_i` (`RegularChart.chartValue`) on the base ball (`ChartFlow.ballFun`); `0` on the
indices whose chart window does not reach back to `t*` before the slab start `t₀`. -/
noncomputable def chartFlowHeat (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart)
    (hn : ∀ k, (ψ k).dim = n) (yk : ∀ k, (ψ k).Carrier) (tk : ℕ → ℝ) (rc : ℝ) {tStar : ℝ}
    (hA : tStar ∈ A) (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ) (t₀ : ℝ) (i : ℕ) :
    ℝ → baseBall (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
      (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
      (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point rc → ℝ :=
  open scoped Classical in
  if tStar - tk i < t₀ ∧ Ioo tStar (tk i + rc ^ 2) ⊆ (ψ i).times then
    ((ψ i).toChartFlow (yk i) (tk i)).ballFun (hn i) rc
      ((ψ i).chartValue (spaceTimeHeat C hA G (some (φ₀ i))))
  else 0

/-- The chart heat lift on a good index. -/
theorem chartFlowHeat_eq_of_good (tk : ℕ → ℝ) {tStar : ℝ} (hA : tStar ∈ A)
    (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ) (t₀ : ℝ) (i : ℕ)
    (hi : tStar - tk i < t₀ ∧ Ioo tStar (tk i + rc ^ 2) ⊆ (ψ i).times) :
    chartFlowHeat ψ hn yk tk rc hA G t₀ i = ((ψ i).toChartFlow (yk i) (tk i)).ballFun (hn i) rc
      ((ψ i).chartValue (spaceTimeHeat C hA G (some (φ₀ i)))) :=
  ite_eq_left hi

/-- The chart heat lift on a bad index is `0`. -/
theorem chartFlowHeat_eq_of_not_good (tk : ℕ → ℝ) {tStar : ℝ} (hA : tStar ∈ A)
    (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ) (t₀ : ℝ) (i : ℕ)
    (hi : ¬(tStar - tk i < t₀ ∧ Ioo tStar (tk i + rc ^ 2) ⊆ (ψ i).times)) :
    chartFlowHeat ψ hn yk tk rc hA G t₀ i = 0 :=
  ite_eq_right hi

/-- The chart heat lift on a good index, pointwise: the chart value at the time `σ + t_i`. -/
theorem chartFlowHeat_of_good (tk : ℕ → ℝ) {tStar : ℝ} (hA : tStar ∈ A)
    (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ) (t₀ : ℝ) (i : ℕ)
    (hi : tStar - tk i < t₀ ∧ Ioo tStar (tk i + rc ^ 2) ⊆ (ψ i).times) (σ : ℝ)
    (x : baseBall (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
      (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
      (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point rc) :
    chartFlowHeat ψ hn yk tk rc hA G t₀ i σ x =
      (ψ i).chartValue (spaceTimeHeat C hA G (some (φ₀ i))) (σ + tk i)
        (((ψ i).toChartFlow (yk i) (tk i)).uncast (hn i) x.val) :=
  congrFun (congrFun (chartFlowHeat_eq_of_good tk hA G t₀ i hi) σ) x

/-- **IC-45's binders for the chart heat lifts, per index**: on `(t₀, r²/3)` each `u_i` is
smooth, solves the heat equation of the base-ball flow, and is bounded by `‖G‖`. On a good index
this is Definition 9.11(4) for `ψ_i` on `(t*, t_i + r²)` (`RegularChart.heat`) read on the base
ball; on a bad index `u_i = 0`. -/
theorem chartFlowHeat_spec (hrc : 0 < rc) (tk : ℕ → ℝ) {tStar : ℝ} (hA : tStar ∈ A)
    (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ) (t₀ : ℝ) (i : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (chartFlowHeat ψ hn yk tk rc hA G t₀ i))
        (Ioo t₀ (rc ^ 2 / 3) ×ˢ univ) ∧
      (∀ σ ∈ Ioo t₀ (rc ^ 2 / 3), ∀ x,
        HasDerivAt (fun σ' => chartFlowHeat ψ hn yk tk rc hA G t₀ i σ' x)
          (laplacian (LeviCivita ((ballSolution
              (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
              (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
              (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point rc (rc ^ 2)
              (pow_pos hrc 2)).base.metric σ))
            ((ballSolution (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).metric
              (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).time
              (((ψ i).toChartFlow (yk i) (tk i)).castDim (hn i)).point rc (rc ^ 2)
              (pow_pos hrc 2)).base.metric σ)
            (chartFlowHeat ψ hn yk tk rc hA G t₀ i σ) x) σ) ∧
      ∀ σ x, |chartFlowHeat ψ hn yk tk rc hA G t₀ i σ x| ≤ ‖G‖ := by
  by_cases hi : tStar - tk i < t₀ ∧ Ioo tStar (tk i + rc ^ 2) ⊆ (ψ i).times
  · obtain ⟨U, hUb, hUv⟩ := spaceTimeHeat_heatFlow hA G (some (φ₀ i))
      (hi.2.trans (ψ i).times_subset) fun w hw => hw.1.le
    have hheat : ∀ c₁ d₁ (hcd : c₁ ≤ d₁), tStar < c₁ → d₁ < tk i + rc ^ 2 →
        IsHeatOn (RealTimeInterval.closed c₁ d₁ hcd) (leviCivitaFamily (ψ i).metric)
          ((ψ i).chartValue (spaceTimeHeat C hA G (some (φ₀ i)))) :=
      fun c₁ d₁ hcd h₁ h₂ => (ψ i).heat (Ioo tStar (tk i + rc ^ 2)) hi.2 ordConnected_Ioo
        (fun w hw => ⟨(tStar + w) / 2, ⟨by linarith [hw.1], by linarith [hw.1, hw.2]⟩,
          by linarith [hw.1]⟩)
        U ⟨‖G‖, hUb⟩ _
        (fun w hw y => (RegularChart.chartValue_of_mem _ _ (hi.2 hw) y).trans (hUv ⟨w, hw⟩ _).symm)
        c₁ ⟨h₁, hcd.trans_lt h₂⟩ d₁ ⟨h₁.trans_le hcd, h₂⟩ hcd
    have hspec := ChartFlow.ballFun_heat_spec ((ψ i).toChartFlow (yk i) (tk i)) (hn i) hrc
      (a := t₀) (b := rc ^ 2 / 3) (by change tStar ≤ t₀ + tk i; linarith [hi.1])
      (by change rc ^ 2 / 3 + tk i ≤ tk i + rc ^ 2; linarith [pow_pos hrc 2]) hheat
    rw [chartFlowHeat_eq_of_good tk hA G t₀ i hi]
    exact ⟨hspec.1, hspec.2, fun σ x => RegularChart.abs_chartValue_le _ (norm_nonneg G)
      (abs_spaceTimeHeat_le hA G _) _ _⟩
  · rw [chartFlowHeat_eq_of_not_good tk hA G t₀ i hi]
    exact ⟨contMDiffOn_const, fun σ _ x =>
      (hasDerivAt_const σ (0 : ℝ)).congr_deriv (laplacian_const _ _ 0 x).symm,
      fun σ x => by simp⟩

variable {hrc : 0 < rc} {r₁ R₁ : ℝ}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hrc r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}

/-- **The lift identity at one chart triple** `x = (m, φ, χ)`: at the window time `w` (if `w` is a
time of the chart `φ`) and the point `p` of the limit domain, the pulled-back function at the
stage `w - t_{φ₀ (L.sub k)}` is the heat flow from `t*` of `G` on `X^m` at `φ(χ(p), w)`. Stated
for a chart triple so that it transports along `IsChartRealization.chartTriple_eq`. -/
def HeatLiftAt
    (L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
      hrc r₁ R₁)
    (u : ∀ i, ℝ → baseBall (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).metric
      (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).time
      (((ψ i).toChartFlow (yk i) (xs (φ₀ i)).time).castDim (hn i)).point rc → ℝ)
    {tStar : ℝ} (hA : tStar ∈ A) (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ) (k : ℕ) (w : ℝ) (p : L.domain)
    (x : Σ m : ℕ, Σ φ : (P (some m)).flow.RegularChart, L.domain → φ.Carrier) : Prop :=
  ∀ hwm : w ∈ x.2.1.times,
    L.pullbackFun u k (w - ((xs (φ₀ (L.sub k))).time : ℝ), p.val) =
      spaceTimeHeat C hA G (some x.1) (x.2.1.toSpaceTime (x.2.2 p, ⟨w, hwm⟩))

/-- **The lift identity at the chart data's triple** `(φ₀ (L.sub k), ψ (L.sub k), L.toChart k)`,
on a good index (structured as one `.trans` of abstract-time lemmas, to avoid unfolding chart
terms). -/
theorem heatLiftAt_chart {tStar : ℝ} (hA : tStar ∈ A) (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ) {t₀ : ℝ}
    (k : ℕ) (hk : tStar - ((xs (φ₀ (L.sub k))).time : ℝ) < t₀ ∧
      Ioo tStar ((xs (φ₀ (L.sub k))).time + rc ^ 2) ⊆ (ψ (L.sub k)).times) (w : ℝ)
    (p : L.domain) :
    HeatLiftAt L (chartFlowHeat ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) rc hA G t₀)
      hA G k w p ⟨φ₀ (L.sub k), ψ (L.sub k), L.toChart k⟩ := by
  intro hwm
  exact (chartFlowHeat_of_good (ψ := ψ) (hn := hn) (yk := yk) (C := C)
    (fun k => ((xs (φ₀ k)).time : ℝ)) hA G t₀ (L.sub k) hk _ _).trans
    (RegularChart.chartValue_of_eq (ψ (L.sub k)) _ (sub_add_cancel w _) hwm _)

namespace Realization

/-- **The chart heat lifts are heat-flow lifts** (`Realization.IsHeatLift`) when the indices are
eventually good: the lift identity at the chart data's triple, transported to `D` by one rewrite
along `IsChartRealization.chartTriple_eq`. -/
theorem IsChartRealization.isHeatLift (h : D.IsChartRealization ψ hn yk) {tStar : ℝ}
    (hA : tStar ∈ A) (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ) {t₀ : ℝ}
    (hev : ∀ᶠ k in atTop, tStar - ((xs (φ₀ (L.sub k))).time : ℝ) < t₀ ∧
      Ioo tStar ((xs (φ₀ (L.sub k))).time + rc ^ 2) ⊆ (ψ (L.sub k)).times) :
    D.IsHeatLift hA G (chartFlowHeat ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) rc hA G t₀) := by
  filter_upwards [hev] with k hk w hw p
  have key := heatLiftAt_chart (L := L) hA G k hk w p
  rw [← h.chartTriple_eq k] at key
  exact key (D.window_openTimes k (Ioo_subset_Icc_self hw)).1

/-- **A chart realization provides heat-flow lifts** (`Realization.HeatLiftProvider`): the chart
heat lifts satisfy IC-45's binders on `(t₀, r²/3)` (`chartFlowHeat_spec`), and the indices are
eventually good, since `t_{φ₀ (L.sub k)} → t(x_∞)` and the chart windows
`[t_i - r², t_i + r²]` lie in the open times of the charts (`hwk`). -/
theorem IsChartRealization.heatLiftProvider (h : D.IsChartRealization ψ hn yk)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes) :
    D.HeatLiftProvider := by
  intro tStar htw hA G t₀ ht₀
  have hspec := fun k => chartFlowHeat_spec (C := C) (ψ := ψ) (hn := hn) (yk := yk) hrc
    (fun k => ((xs (φ₀ k)).time : ℝ)) hA G t₀ (L.sub k)
  refine ⟨chartFlowHeat ψ hn yk (fun k => ((xs (φ₀ k)).time : ℝ)) rc hA G t₀,
    fun k => (hspec k).1, fun k => (hspec k).2.1, fun k σ _ x => (hspec k).2.2 σ x,
    h.isHeatLift hA G ?_⟩
  have hT : Tendsto (fun k => tStar - ((xs (φ₀ (L.sub k))).time : ℝ)) atTop
      (𝓝 (tStar - xInf.time)) :=
    tendsto_const_nhds.sub D.tendsto_base_time
  filter_upwards [hT.eventually (gt_mem_nhds ht₀)] with k hk
  refine ⟨hk, fun σ hσ => (hwk (L.sub k) ⟨?_, hσ.2.le⟩).1⟩
  have hwin := (D.window k tStar htw).1
  linarith [hσ.1, sq_nonneg rc]

end Realization

/-- **Claim 9.23.8(b) for chart realizations** (`Cl_chi_chart`(b), l.5918, proof l.5923; the L6b
headline): for a chart realization `D` of chart flows with the bounds of Definition 9.20 (`hb`)
and chart windows in the open chart times (`hwk`), every kernel extension `X` of every limit map
of `D` satisfies the frozen `KernelExtension.HeatField` (Definition 9.11(4) for `φ_∞`). IC-45's
hypotheses come from `hb` (`ChartFlowLimit.isSolutionOn_toSolutionOn`; `hb` is used only through
`(hb _).isRicciFlowOn`, the binder kept to match CP-M-c's export), the lifts from `hwk`. -/
theorem KernelExtension.heatField_of_isChartRealization {α : ℝ} {Φ : LimitMap D} {Cs : ℝ}
    (X : KernelExtension Φ Cs) (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes) :
    X.HeatField :=
  X.heatField_of_lift (ChartFlowLimit.isSolutionOn_toSolutionOn hb L)
    (ChartFlowLimit.Icc_window_subset_carrier rc) (ChartFlowLimit.Ioo_window_subset_regular rc)
    (h.heatLiftProvider hwk)

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartHeatTools
import RicciFlow.Bamler.MetricFlow.ConjugateFlowWeakConvergence
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicSlab
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitRestrict

/-!
# Claim 9.23.4(b), (d) on `Q` and Claim 9.23.8(b) from heat-flow lifts

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23: Claim 9.23.4(b), (d) (`Cl_chi_infty_basic_prop`, arXiv v2
`synthflow31-arxiv-2.tex`, statement l.5631–5649, (b) l.5638–5640, (d) l.5642; proof of (b)
l.5654–5657, of (d) l.5663–5680) and Claim 9.23.8(b) (`Cl_chi_chart`, l.5915–5920, proof
l.5923). Lane L6b, checkpoint CP-H1b: the frozen field `KernelExtension.HeatField`
(Definition 9.11(4) for `φ_∞`, `Lemma923ChartFields`) for every realization `D` whose flows carry
heat-flow lifts (`Realization.HeatLiftProvider`) and satisfy the hypotheses of the smooth
heat-flow limit (`LocalFlowLimit.exists_heat_smooth_limit_of_le`, IC-45/IC-74). The provider is
built for chart realizations in CP-H2.

## The route

Fix a uniformly bounded heat flow `u` of `X^∞` over a left-open order-connected `J'` in the
window and `[c, d] ⊆ J'`.

1. Choose `s₀ < c` in `J'` and `t* ∈ Q ∩ (s₀, c)`. By Proposition 3.12(a) `u_{t*}` is Lipschitz
   (`HeatFlow.exists_lipschitzWith_of_abs_le`); extend it through `φ^∞_{t*}` to a bounded
   Lipschitz `G` on `Z_{t*}` (`exists_boundedLipschitz_extension`, the clamped McShane extension:
   the printed `u*` of l.5665–5668 need not be bounded above, a gap in the printed proof repaired
   by the clamp, see `Lemma923ChartHeatTools`).
2. A `HeatLiftProvider` gives functions `u_i` on the flows of `L`, smooth heat solutions bounded by
   `‖G‖` on a slab `(t₀, t)` with `t₀ > t* - t(x_∞)`, whose pull-backs are eventually the heat
   flows from `t*` of `G` on `X^{idx k}` read at the slices (`Realization.IsHeatLift`).
3. **Claim 9.23.4(b) on `Q`** (`LimitMap.exists_heat_limit_eq`): along `Φ.d` and a further
   subsequence the pull-backs converge to a smooth `V` solving the heat equation of the limit flow
   (IC-45 on `L.restrict Φ.d`), and at the times `w ∈ Q` after `t*`, `V` is the heat flow from
   `t*` of `G` on `X^∞` read through `φ_{∞,w}`: the slices converge in `Z_w`
   (`LimitMap.tendsto_point`), so their kernels converge in `W₁` in `Z_{t*}` (Claim 9.23.1,
   `Realization.eventually_wassersteinOnePrimal_kernel_le`), and `spaceTimeHeat` is `K`-Lipschitz
   in that distance (`ofReal_abs_spaceTimeHeat_sub_le`, the display of l.5672–5678).
4. **Claim 9.23.4(d) on `Q`** (`KernelExtension.exists_heat_eq_on_Q`): on `X^∞` the heat flow from
   `t*` of `G` is `u` (reproduction law), so `V = u ∘ φ_∞` (re-centred at `t(x_∞)`) at the times
   of `Q ∩ J'` after `t*`.
5. **Claim 9.23.8(b)** (`KernelExtension.heatField_of_lift`, l.5923): both sides are continuous in
   time (`V` is smooth; `u ∘ φ_∞` by Proposition 3.34(f_new) and Claim 9.23.7(a),
   `KernelExtension.tendsto_value_map`), so they agree on `[c, d] × M'` (approach `w` from the left
   through `Q`), and `Realization.isHeatOn_of_limit` gives the classical heat equation of `g'|M'`
   on `[c, d]`.

## Main definitions

* `Lemma923Map.Realization.IsHeatLift`: eventually in `k`, the pulled-back functions at the
  shifted window times are the heat flows from `t*` of `G` on `X^{idx k}` at the slices.
* `Lemma923Map.Realization.HeatLiftProvider`: heat-flow lifts with the binders of IC-45 exist for
  every `t*` in the window, every datum `G` and every slab start `t₀ > t* - t(x_∞)`.

## Main results

* `Lemma923Map.ofReal_abs_spaceTimeHeat_sub_le`: `|H_o(z) - H_{o'}(z')| ≤ K · W₁` of the pushed
  kernels at `t*`, for a `K`-Lipschitz datum.
* `Lemma923Map.LimitMap.exists_heat_limit_eq`: **Claim 9.23.4(b) on `Q`**, for the lifts of one
  bounded Lipschitz datum.
* `Lemma923Map.KernelExtension.exists_heat_eq_on_Q`: **Claim 9.23.4(d) on `Q`**.
* `Lemma923Map.KernelExtension.heatField_of_lift`: **Claim 9.23.8(b)**, the frozen
  `KernelExtension.HeatField`, from IC-45's hypotheses and a lift provider (`D`-generic).

## Labels

* `LimitMap.exists_heat_limit_eq` (Claim 9.23.4(b) on `Q` in the form (d) consumes: the heat
  flows from one `t* ∈ Q` of one bounded Lipschitz datum, given as lifts on a terminal slab; the
  convergence is not exported) and `KernelExtension.exists_heat_eq_on_Q` (Claim 9.23.4(d) on `Q`,
  local in time: one `V` per `t*` and slab start) are **P given the hypotheses; C on `MassPos`
  through `Φ` and on the corrected domain** (inherited, as IC-67: the realization's window
  `(lo, hi)` for `I'`, `M' = D.space`, `Q` its good times), **no new ground**. The single datum,
  the slab start and the eventual lift identity describe the forms proved; they are not grounds.
* The clamp of the extension repairs a gap in the printed proof (TeX l.5665–5668: the infimal
  extension `u*` is unbounded above); it is not a ground.
* `KernelExtension.heatField_of_lift` is **C given `HeatLiftProvider` and IC-45's `hS`, `hslab`,
  `hreg`**, on the same inherited grounds; it is `D`-generic.
* `ofReal_abs_spaceTimeHeat_sub_le` is **P**; `Realization.IsHeatLift` and
  `Realization.HeatLiftProvider` are new predicates (D).
* There is no new K. Claim 9.23.4(a), (c) and Claim 9.23.8(a) are not treated here (lane L6c).
  Wording per R-AIR12 F1.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open MeasureTheory.ProbabilityMeasure ProbabilityTheory
open scoped Manifold ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {n : ℕ} {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

/-- **The heat flows from `t*` of a Lipschitz datum depend Lipschitz-continuously on the kernels**
(the display of l.5672–5678, one index at a time): for a `K`-Lipschitz datum `G` on `Z_{t*}` and
points `z`, `z'` of two flows of the correspondence at which `t*` is embedded and earlier than
their times, `|H_o(z) - H_{o'}(z')|` is at most `K` times the `W₁` distance in `Z_{t*}` of the
pushed-forward conjugate heat kernels `(φ_{t*})_* ν_{z; t*}`, `(φ'_{t*})_* ν_{z'; t*}`. -/
theorem ofReal_abs_spaceTimeHeat_sub_le {tStar : ℝ} (hA : tStar ∈ A)
    (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ) {K : ℝ≥0} (hG : LipschitzWith K G) {o o' : Option ℕ}
    (hc : tStar ∈ C.times o) (hc' : tStar ∈ C.times o') (z : (P o).flow.SpaceTime)
    (z' : (P o').flow.SpaceTime) (hz : tStar ≤ (z.time : ℝ)) (hz' : tStar ≤ (z'.time : ℝ)) :
    ENNReal.ofReal |spaceTimeHeat C hA G o z - spaceTimeHeat C hA G o' z'| ≤
      K * wassersteinOnePrimal
        (((P o).flow.kernelProbability ⟨tStar, C.subset_domain o hc⟩ z.time hz z.point).map
          (C.embedding o ⟨tStar, hc⟩))
        (((P o').flow.kernelProbability ⟨tStar, C.subset_domain o' hc'⟩ z'.time hz'
          z'.point).map (C.embedding o' ⟨tStar, hc'⟩)) := by
  rw [spaceTimeHeat_of_mem hA G hc z hz, spaceTimeHeat_of_mem hA G hc' z' hz']
  exact abs_integral_comp_sub_le_mul_wassersteinOnePrimal
    ((P o).flow.kernelProbability ⟨tStar, C.subset_domain o hc⟩ z.time hz z.point)
    ((P o').flow.kernelProbability ⟨tStar, C.subset_domain o' hc'⟩ z'.time hz' z'.point)
    (C.measurable_embedding o ⟨tStar, hc⟩) (C.measurable_embedding o' ⟨tStar, hc'⟩) G hG

namespace Realization

/-- **Heat-flow lifts of a datum `G` along the realization** (the hypothesis of Claim 9.23.4(b)
in the form used by (d), l.5668–5679): eventually in `k`, the pulled-back functions
`L.pullbackFun u k` at the shifted window times `w - τ_k` are the heat flows from `t*` of `G` on
`X^{idx k}` (`spaceTimeHeat`) at the slice points `φ_{k,w}(p)`. -/
def IsHeatLift (D : Realization P C J H L τ xInf xs) {tStar : ℝ} (hA : tStar ∈ A)
    (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ) (u : ∀ i, ℝ → M i → ℝ) : Prop :=
  ∀ᶠ k in atTop, ∀ w (hw : w ∈ Ioo D.lo D.hi) (p : L.domain),
    L.pullbackFun u k (w - τ (L.sub k), p.val) =
      spaceTimeHeat C hA G (some (D.idx k)) ⟨⟨w, D.times_some k hw⟩, D.slice k hw p⟩

/-- **Heat-flow lifts exist for every datum and slab start** (what a chart realization provides,
CP-H2): for every `t*` in the window, every bounded continuous `G` on `Z_{t*}` and every
`t₀ > t* - t(x_∞)`, there are functions `u i` on the flows of `L` that are smooth on
`(t₀, t) × M_{sub k}`, solve the heat equation of `g_{sub k}` there and are bounded by `‖G‖` there
(the binders of `LocalFlowLimit.exists_heat_smooth_limit_of_le`), and whose pull-backs are
heat-flow lifts of `G`. -/
def HeatLiftProvider (D : Realization P C J H L τ xInf xs) : Prop :=
  ∀ (tStar : ℝ), tStar ∈ Ioo D.lo D.hi → ∀ (hA : tStar ∈ A) (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ)
    (t₀ : ℝ), tStar - (xInf.time : ℝ) < t₀ →
    ∃ u : ∀ i, ℝ → M i → ℝ,
      (∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (u (L.sub k))) (Ioo t₀ t ×ˢ univ)) ∧
      (∀ k, ∀ σ ∈ Ioo t₀ t, ∀ x, HasDerivAt (fun σ' => u (L.sub k) σ' x)
        (laplacian (LeviCivita (g (L.sub k) σ)) (g (L.sub k) σ) (u (L.sub k) σ) x) σ) ∧
      (∀ k, ∀ σ ∈ Ioo t₀ t, ∀ x, |u (L.sub k) σ x| ≤ ‖G‖) ∧
      D.IsHeatLift hA G u

end Realization

/-- **Claim 9.23.4(b) on `Q`, for the lifts of one datum** (`Cl_chi_infty_basic_prop`(b),
l.5638–5640, in the form used by (d), l.5668–5679): let `G` be a `K`-Lipschitz datum on `Z_{t*}`,
`t* ∈ Q`, and `u` functions on the flows of `L` with the binders of IC-45 on `(t₀, t)` whose
pull-backs are heat-flow lifts of `G`. Then the smooth limit `V` of the pull-backs (along `Φ.d`
and a further subsequence) is smooth on `(t₀, t) × domain`, solves the heat equation of the limit
flow, and at the times `w ∈ Q` after `t*` (with `w - t(x_∞) ∈ (t₀, t)`) it is the heat flow from
`t*` of `G` on `X^∞` read through `φ_{∞,w}`. -/
theorem LimitMap.exists_heat_limit_eq [∀ i, SigmaCompactSpace (M i)] (Φ : LimitMap D)
    {Dt : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) Dt))
    (hslab : Icc ((s + t) / 2) t ⊆ Dt.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ Dt.regular)
    {tStar : ℝ} (htQ : tStar ∈ Φ.Q) (hA : tStar ∈ A) (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ) {K : ℝ≥0}
    (hG : LipschitzWith K G) {t₀ : ℝ} (ht₀ : (s + t) / 2 ≤ t₀) (ht₀t : t₀ < t)
    (u : ∀ i, ℝ → M i → ℝ) {B : ℝ}
    (hu : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u (L.sub k))) (Ioo t₀ t ×ˢ univ))
    (hPDE : ∀ k, ∀ σ ∈ Ioo t₀ t, ∀ x, HasDerivAt (fun σ' => u (L.sub k) σ' x)
      (laplacian (LeviCivita (g (L.sub k) σ)) (g (L.sub k) σ) (u (L.sub k) σ) x) σ)
    (hB : ∀ k, ∀ σ ∈ Ioo t₀ t, ∀ x, |u (L.sub k) σ x| ≤ B)
    (hlift : D.IsHeatLift hA G u) :
    ∃ V : ℝ × L.Q → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ V (Ioo t₀ t ×ˢ (L.domain : Set L.Q)) ∧
      (∀ σ ∈ Ioo t₀ t, ∀ x : L.domain, HasDerivAt (fun σ' => V (σ', x.val))
        (laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => V (σ, z.val)) x)
        σ) ∧
      ∀ w (hw : w ∈ Φ.Q), tStar < w → w - (xInf.time : ℝ) ∈ Ioo t₀ t → ∀ p : D.space,
        V (w - xInf.time, (p : L.domain).val) =
          spaceTimeHeat C hA G none ⟨⟨w, D.times_none (Φ.good w hw).1⟩, Φ.map w hw p⟩ := by
  obtain ⟨φ, V, hφ, hVs, hVl, -, -, hVpde, -⟩ :=
    (L.restrict Φ.d Φ.strictMono_d).exists_heat_smooth_limit_of_le (D := Dt)
      (fun k => hS (Φ.d k)) hslab hreg ht₀ ht₀t u (fun k => hu (Φ.d k)) (fun k => hPDE (Φ.d k))
      (fun k => hB (Φ.d k))
  refine ⟨V, hVs, hVpde, fun w hw htw hwT p => ?_⟩
  have hgt := Φ.good tStar htQ
  have hgw := Φ.good w hw
  have hk : Tendsto (fun n => Φ.d (φ n)) atTop atTop := (Φ.strictMono_d.comp hφ).tendsto_atTop
  have hev := (hk.eventually hlift).and
    ((hk.eventually (D.eventually_mem_times_some hgw.1 hgw.2.1)).and
      (hk.eventually (D.eventually_mem_times_some hgt.1 hgt.2.1)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  set ρ : ℕ → ℕ := fun n => φ (n + N) with hρdef
  have hρ : StrictMono ρ := hφ.comp fun a b h => Nat.add_lt_add_right h N
  -- (A) the limit along the moving stage `w - τ_k → w - t(x_∞)`
  have hA' : Tendsto (fun n => L.pullbackFun u (Φ.d (ρ n))
      (w - τ (L.sub (Φ.d (ρ n))), (p : L.domain).val)) atTop
      (𝓝 (V (w - xInf.time, (p : L.domain).val))) := by
    have hmem : (w - (xInf.time : ℝ), (p : L.domain).val) ∈ Ioo t₀ t ×ˢ (L.domain : Set L.Q) :=
      ⟨hwT, (p : L.domain).2⟩
    have hg : Tendsto (fun n => (w - τ (L.sub (Φ.d (φ n))), (p : L.domain).val)) atTop
        (𝓝[Ioo t₀ t ×ˢ (L.domain : Set L.Q)] (w - (xInf.time : ℝ), (p : L.domain).val)) := by
      have hT := (tendsto_const_nhds (x := w)).sub (D.tendsto_base_time.comp hk)
      refine tendsto_nhdsWithin_iff.2 ⟨hT.prodMk_nhds tendsto_const_nhds, ?_⟩
      filter_upwards [hT.eventually (isOpen_Ioo.mem_nhds hwT)] with n hn
      exact ⟨hn, (p : L.domain).2⟩
    exact (hVl.tendsto_comp (hVs.continuousOn _ hmem) hmem hg).comp (tendsto_add_atTop_nat N)
  -- (C) the heat flows from `t*` on `X^{idx}` at the converging slices
  have hc₂ : ∀ n, w ∈ C.times (some (D.idx (Φ.d (ρ n)))) := fun n =>
    (hN (n + N) (Nat.le_add_left N n)).2.1
  have hct : ∀ n, tStar ∈ C.times (some (D.idx (Φ.d (ρ n)))) := fun n =>
    (hN (n + N) (Nat.le_add_left N n)).2.2
  have hz := Φ.tendsto_point hw p hρ.tendsto_atTop hc₂
  have hW := fun (ε : ℝ≥0∞) (hε : 0 < ε) =>
    D.eventually_wassersteinOnePrimal_kernel_le hgt hgw htw (ρ := Φ.d ∘ ρ)
      (Φ.strictMono_d.comp hρ) hc₂ (fun n => D.slice (Φ.d (ρ n)) hgw.1 p) (Φ.map w hw p) hz hε
  have hC' : Tendsto (fun n => spaceTimeHeat C hA G (some (D.idx (Φ.d (ρ n))))
      ⟨⟨w, D.times_some _ hgw.1⟩, D.slice (Φ.d (ρ n)) hgw.1 p⟩) atTop
      (𝓝 (spaceTimeHeat C hA G none ⟨⟨w, D.times_none hgw.1⟩, Φ.map w hw p⟩)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / (K + 1)) := ENNReal.ofReal_pos.2 (by positivity)
    filter_upwards [hW _ hδ] with n hn
    have h1 := (ofReal_abs_spaceTimeHeat_sub_le hA G hG (hct n) hgt.2.2.1
      ⟨⟨w, D.times_some _ hgw.1⟩, D.slice (Φ.d (ρ n)) hgw.1 p⟩
      ⟨⟨w, D.times_none hgw.1⟩, Φ.map w hw p⟩ htw.le htw.le).trans
      (mul_le_mul' le_rfl (hn (hct n)))
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    rw [Real.dist_eq]
    refine h1.trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  refine tendsto_nhds_unique hA' (hC'.congr' ?_)
  filter_upwards with n
  exact ((hN (n + N) (Nat.le_add_left N n)).1 w hgw.1 p).symm

namespace KernelExtension

/-- **Claim 9.23.4(d) on `Q`** (`Cl_chi_infty_basic_prop`(d), l.5642, proof l.5663–5680,
corrected): for a uniformly bounded heat flow `u` of `X^∞` over a left-open `J'` in the window
and `t* ∈ Q ∩ J'`, a lift provider and IC-45's hypotheses give, for every slab start
`t₀ ∈ [(s + t)/2, t)` with `t₀ > t* - t(x_∞)`, a function `V` smooth on `(t₀, t) × domain`
solving the heat equation of the limit flow, equal to `u ∘ φ_∞` (re-centred at `t(x_∞)`) at the
times of `Q ∩ J'` after `t*`. The datum is the clamped Lipschitz extension of `u_{t*}` (the repair
of the printed `u*`, TeX l.5665–5668). -/
theorem exists_heat_eq_on_Q [∀ i, SigmaCompactSpace (M i)] (X : KernelExtension Φ Cs)
    {Dt : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) Dt))
    (hslab : Icc ((s + t) / 2) t ⊆ Dt.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ Dt.regular)
    (hprov : D.HeatLiftProvider) {J' : Set ℝ} (hJ : J' ⊆ Ioo D.lo D.hi)
    (hleft : ∀ t ∈ J', ∃ s ∈ J', s < t)
    (u : ((P none).flow.restrict (hJ.trans D.times_none)).HeatFlow) {B : ℝ}
    (hB : ∀ t y, |u.value t y| ≤ B) {tStar : ℝ} (htQ : tStar ∈ Φ.Q) (htJ : tStar ∈ J')
    {t₀ : ℝ} (ht₀ : (s + t) / 2 ≤ t₀) (ht₀t : t₀ < t) (htt₀ : tStar - (xInf.time : ℝ) < t₀) :
    ∃ V : ℝ × L.Q → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ V (Ioo t₀ t ×ˢ (L.domain : Set L.Q)) ∧
      (∀ σ ∈ Ioo t₀ t, ∀ x : L.domain, HasDerivAt (fun σ' => V (σ', x.val))
        (laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => V (σ, z.val)) x)
        σ) ∧
      ∀ w (hwJ : w ∈ J'), w ∈ Φ.Q → tStar < w → w - (xInf.time : ℝ) ∈ Ioo t₀ t →
        ∀ p : D.space, V (w - xInf.time, (p : L.domain).val) =
          u.value ⟨w, hwJ⟩ (X.map w (hJ hwJ) p) := by
  obtain ⟨s₀, hs₀, hs₀t⟩ := hleft tStar htJ
  have hgt := Φ.good tStar htQ
  obtain ⟨K, hK⟩ := HeatFlow.exists_lipschitzWith_of_abs_le _ u ⟨s₀, hs₀⟩ ⟨tStar, htJ⟩ hs₀t
    (C := B) fun y => hB _ y
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ⟨tStar, htJ⟩
    (X.map tStar (hJ htJ) ⟨_, D.center_mem_space⟩))
  obtain ⟨G, hGK, -, hGe⟩ := exists_boundedLipschitz_extension
    (C.isometry_embedding none ⟨tStar, hgt.2.2.1⟩) hK hB0 fun y => hB ⟨tStar, htJ⟩ y
  obtain ⟨ul, hul, hulP, hulB, hlift⟩ :=
    hprov tStar (hJ htJ) (C.subset_ambient none hgt.2.2.1) G t₀ htt₀
  obtain ⟨V, hVs, hVpde, hVeq⟩ := Φ.exists_heat_limit_eq hS hslab hreg htQ _ G hGK ht₀ ht₀t ul
    hul hulP hulB hlift
  refine ⟨V, hVs, hVpde, fun w hwJ hwQ htw hwT p => ?_⟩
  rw [hVeq w hwQ htw hwT p, X.map_eq_apply hwQ (hJ hwJ) p]
  exact spaceTimeHeat_none_eq (hJ.trans D.times_none) u htJ hgt.2.2.1 _ G hGe hwJ htw.le _

/-- **Claim 9.23.8(b) (Definition 9.11(4) for `φ_∞`) from heat-flow lifts** (`Cl_chi_chart`(b),
l.5918, proof l.5923; the `D`-generic headline of CP-H1b): if the flows of `L` are Ricci flows on
an interval `Dt` containing the convergence window (IC-45's `hS`, `hslab`, `hreg`) and the
realization provides heat-flow lifts, then every kernel extension `X` satisfies the frozen
`KernelExtension.HeatField`. For `w ∈ [c, d]`, `V(w - t(x_∞), ·) = u_w ∘ φ_{∞,w}` on `M'` follows
from Claim 9.23.4(d) on `Q` by approaching `w` from the left through `Q`, with the continuity of
`V` and of `u ∘ φ_∞` (Proposition 3.34(f_new), Claim 9.23.7(a)). -/
theorem heatField_of_lift [∀ i, SigmaCompactSpace (M i)] (X : KernelExtension Φ Cs)
    {Dt : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) Dt))
    (hslab : Icc ((s + t) / 2) t ⊆ Dt.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ Dt.regular)
    (hprov : D.HeatLiftProvider) : X.HeatField := by
  intro J' hJ hord hleft u hu v hv c hc d hd hcd
  obtain ⟨B, hB⟩ := hu
  obtain ⟨s₀, hs₀, hs₀c⟩ := hleft c hc
  obtain ⟨σs, hσQ, hσ, -⟩ := Φ.exists_seq_left (hJ hc) hs₀c
  have htJ : σs 0 ∈ J' := hord.out hs₀ hc ⟨(hσ 0).1.le, (hσ 0).2.le⟩
  have hT₁ := D.sub_time_mem_Ioo (hJ htJ)
  have hT₂ := D.sub_time_mem_Ioo (hJ hc)
  have hT₃ := D.sub_time_mem_Ioo (hJ hd)
  obtain ⟨V, hVs, hVpde, hVeq⟩ := X.exists_heat_eq_on_Q hS hslab hreg hprov hJ hleft u hB
    (hσQ 0) htJ (t₀ := (σs 0 + c) / 2 - xInf.time) (by linarith [hT₁.1, (hσ 0).2])
    (by linarith [hT₂.2, (hσ 0).2]) (by linarith [(hσ 0).2])
  refine D.isHeatOn_of_limit hVs hVpde hcd (by linarith [(hσ 0).2]) (by linarith [hT₃.2]) v
    fun w hw z => ?_
  have hwJ : w ∈ J' := hord.out hc hd hw
  rw [hv w hwJ z]
  -- approach `w` from the left through `Q`, after `(t* + c) / 2`
  obtain ⟨σ', hσ'Q, hσ', hlim⟩ :=
    Φ.exists_seq_left (hJ hwJ) (b := (σs 0 + c) / 2) (by linarith [(hσ 0).2, hw.1])
  have hσ'J : ∀ k, σ' k ∈ J' := fun k =>
    hord.out htJ hwJ ⟨by linarith [(hσ' k).1, (hσ 0).2], (hσ' k).2.le⟩
  have heq : ∀ k, V (σ' k - xInf.time, (z.1 : L.domain).val) =
      u.value ⟨σ' k, hσ'J k⟩ (X.map (σ' k) (hJ (hσ'J k)) ⟨z.1, z.2⟩) := fun k =>
    hVeq (σ' k) (hσ'J k) (hσ'Q k) (by linarith [(hσ' k).1, (hσ 0).2])
      ⟨by linarith [(hσ' k).1], by linarith [(hσ' k).2, hw.2, hT₃.2]⟩ ⟨z.1, z.2⟩
  have hR := X.tendsto_value_map hJ hord hleft u hB ⟨z.1, z.2⟩ hwJ hσ'J hlim
  have hL : Tendsto (fun k => V (σ' k - xInf.time, (z.1 : L.domain).val)) atTop
      (𝓝 (V (w - xInf.time, (z.1 : L.domain).val))) := by
    have hmem : (w - (xInf.time : ℝ), (z.1 : L.domain).val) ∈
        Ioo ((σs 0 + c) / 2 - xInf.time) t ×ˢ (L.domain : Set L.Q) :=
      ⟨⟨by linarith [hw.1, (hσ 0).2], by linarith [hw.2, hT₃.2]⟩, (z.1 : L.domain).2⟩
    have hopen : IsOpen (Ioo ((σs 0 + c) / 2 - xInf.time) t ×ˢ (L.domain : Set L.Q)) :=
      isOpen_Ioo.prod L.domain.isOpen
    exact (hVs.continuousOn.continuousAt (hopen.mem_nhds hmem)).tendsto.comp
      ((hlim.sub_const _).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique hR (hL.congr heq)

end KernelExtension

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end

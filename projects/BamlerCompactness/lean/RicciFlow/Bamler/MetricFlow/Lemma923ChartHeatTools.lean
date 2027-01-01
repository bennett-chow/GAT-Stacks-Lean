/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartFields
import RicciFlow.Bamler.MetricFlow.Lemma923ChartOpen
import RicciFlow.Bamler.MetricFlow.HeatGaussianProfile
import RicciFlow.Geometry.Operator.HeatLocalIsometry
import RicciFlow.Analysis.Heat.EvolvingHeatPDE
import RicciFlow.Topology.MetricSpace.RealExtension

/-!
# Tools for Claim 9.23.8(b): heat flows started at a time, Lipschitz data, PDE bridges

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23: Claim 9.23.4(b), (d) (`Cl_chi_infty_basic_prop`, arXiv v2
`synthflow31-arxiv-2.tex`, l.5631–5649, proof l.5653–5682) and Claim 9.23.8(b) (`Cl_chi_chart`,
l.5915–5923). Lane L6b, checkpoint CP-H1a: the generic tools of the proof of Claim 9.23.4(d), used
by `Lemma923ChartHeatLimit` (CP-H1b) to prove `KernelExtension.HeatField`.

## The proof of Claim 9.23.4(d) and what it needs

The paper fixes `t* ∈ Ĩ ∩ Q`, notes that `u_{∞,t*}` is `L`-Lipschitz (l.5664), extends it to
`u* : Z_{t*} → ℝ` by the infimal (McShane) formula (l.5665–5667), and starts heat flows
`u_{i,t}` on `X^i` from `u* ∘ φ^i_{t*}` (l.5668) to which it applies (b). The tools:

* **Bounded heat flows become Lipschitz** (l.5664): `HeatFlow.exists_lipschitzWith_of_abs_le`,
  from the Gaussian-profile law of Proposition 3.12(a) (`HeatFlow.gaussianProfile_trichotomy`)
  applied to `u + C`. The Gaussian profile there is the CDF of `N(0, 2)`; only its Lipschitz
  constant `gaussianSlope` enters.
* **A bounded Lipschitz extension** (l.5665–5667): `exists_boundedLipschitz_extension`. The
  printed infimal extension `u*` is `L`-Lipschitz with `u* ∘ φ^∞_{t*} = u_{∞,t*}` and bounded
  below by `-C`, but it is **not bounded above** when `Z_{t*}` is unbounded (more precisely, when
  `Z_{t*}` has points arbitrarily far from the image `φ^∞_{t*}(X^∞_{t*})`, since `u* + C` is at
  least `L` times the distance to the image). So the lifts `u_{i,t}` started from
  `u* ∘ φ^i_{t*}` (l.5668) need not satisfy the hypothesis `|u_i| ≤ C` of (b). This is a **gap
  in the printed proof** (TeX l.5665–5668), repaired here by clamping: `min(u*, C)` is still
  `L`-Lipschitz and equals `u_{∞,t*}` on the image, since `|u_{∞,t*}| ≤ C`. The extension used
  is Mathlib's McShane extension (`LipschitzOnWith.extend_real`), taken as an existential, so it
  is clamped on both sides, to `[-C, C]`.
* **Heat flows started at a time** (l.5668): `MetricFlow.heatFlowFrom` (the forward heat flow from
  bounded measurable data at a time `s`, on a restriction to times `≥ s`) and, on the pairs of a
  correspondence, `Lemma923Map.spaceTimeHeat` (the heat flow from `t*` of a datum `G` on `Z_{t*}`,
  read on `X^o`, as a function on space-time; `0` before `t*` or if `t*` is not embedded).
* **Bridges between `IsHeatOn` on closed intervals and the binders of the smooth heat-flow limit**
  (`LocalFlowLimit.exists_heat_smooth_limit_of_le`), and time shifts of classical solutions.
* **The limit read on `M'`** (`Realization.isHeatOn_of_limit`) and **the time continuity of
  `u ∘ φ_∞`** (`KernelExtension.tendsto_value_map`, Proposition 3.34(f_new) with Claim 9.23.7(a)),
  used in the proof of Claim 9.23.8(b) (l.5923).

## Main results

* `MetricFlow.HeatFlow.exists_lipschitzWith_of_abs_le`: a bounded heat flow is Lipschitz at every
  later time.
* `MetricFlow.exists_boundedLipschitz_extension`: a `K`-Lipschitz `f` with `|f| ≤ C` extends
  through an isometry to a `K`-Lipschitz bounded continuous function of norm `≤ C`.
* `MetricFlow.heatFlowFrom`, `MetricFlow.heatFlowFrom_value`,
  `MetricFlow.abs_heatFlowFrom_value_le`: the forward heat flow from a time.
* `SmoothKernel.contMDiffOn_hasDerivAt_of_isHeatOn` (proof from the lead's R-TL consumer
  `hu_hPDE_of_isHeatOn`), `SmoothKernel.isHeatOn_closed_of_contMDiffOn`: `IsHeatOn` on every
  closed subinterval of `(a, b)` is equivalent to smoothness on `(a, b) × N` with the heat
  equation.
* `SmoothKernel.isHeatOn_closed_comp_add`, `SmoothKernel.isHeatOn_closed_comp_shift`: time shifts.
* `Lemma923Map.spaceTimeHeat`, `Lemma923Map.spaceTimeHeat_of_mem`,
  `Lemma923Map.abs_spaceTimeHeat_le`, `Lemma923Map.spaceTimeHeat_none_eq` (on `X^∞` it is the
  heat flow with the datum, by the reproduction law), `Lemma923Map.spaceTimeHeat_heatFlow` (after
  `t*` it is a bounded heat flow of `X^o`).
* `Lemma923Map.Realization.isHeatOn_of_limit`: a smooth solution of the heat equation of the limit
  flow on `(t₀, t) × domain`, re-centred at `t(x_∞)`, solves the heat equation of `g'|M'` on
  every closed subinterval.
* `Lemma923Map.KernelExtension.tendsto_value_map`: `w ↦ u_w(φ_{∞,w}(p))` is continuous along
  sequences of times, for a bounded heat flow `u` over a left-open order-connected `J'`.

## Labels

Everything here is **P** (infrastructure): `exists_lipschitzWith_of_abs_le` is a consequence of
Proposition 3.12(a) (itself proved in corrected form in `HeatGaussianProfile`), the `IsHeatOn`
bridges are the repository's encoding of classical solutions (Theorem 3.36), and
`tendsto_value_map` is Proposition 3.34(f_new) composed with Claim 9.23.7(a) (given the extension
`X : KernelExtension Φ Cs`, whose own labels, **C** on the corrected domain and on `Φ`, are those
of `Lemma923ChartOpen`). `exists_boundedLipschitz_extension` is standard; the clamp is the repair
of the gap in the printed proof at TeX l.5665–5668 described above, and is by itself **not** a
ground for a label C. There is no new K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open ProbabilityTheory
open scoped Manifold ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

universe u v w

/-! ### Flow-level tools -/

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- **A bounded heat flow is Lipschitz at every later time** (the step "`u_{∞,t*}` is
`L`-Lipschitz" of the proof of Claim 9.23.4(d), l.5664): if `|u_s| ≤ C` and `s < t`, then `u_t`
is Lipschitz. From the Gaussian-profile law of Proposition 3.12(a)
(`HeatFlow.gaussianProfile_trichotomy`) applied to `u + C`, with values in `[0, 2C]` at `s`. -/
theorem HeatFlow.exists_lipschitzWith_of_abs_le (F : MetricFlow.{u} I) (u : F.HeatFlow)
    (s t : I) (hst : s < t) {C : ℝ} (hb : ∀ y, |u.value s y| ≤ C) :
    ∃ K : ℝ≥0, LipschitzWith K (u.value t) := by
  set v : F.HeatFlow := HeatFlow.linearCombination F (Finset.univ : Finset (Fin 2)) ![1, C]
    ![u, HeatFlow.const F 1] with hv
  have hval (r : I) (x : F.Slice r) : v.value r x = u.value r x + C := by
    simp [hv, HeatFlow.linearCombination, Fin.sum_univ_two]
  have hrange : ∀ y, v.value s y ∈ Icc 0 (2 * C) := fun y => by
    rw [hval]
    have := abs_le.mp (hb y)
    constructor <;> linarith
  rcases v.gaussianProfile_trichotomy F s t hst hrange with h0 | h1 | ⟨g, hg, hgeq⟩
  · refine ⟨0, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hx := h0 x
    have hy := h0 y
    rw [hval] at hx hy
    simp [show u.value t x = u.value t y by linarith]
  · refine ⟨0, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hx := h1 x
    have hy := h1 y
    rw [hval] at hx hy
    simp [show u.value t x = u.value t y by linarith]
  · refine ⟨_, LipschitzWith.of_dist_le' (K := |2 * C| *
      ((gaussianSlope * (NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)))⁻¹ : ℝ≥0) : ℝ))
      fun x y => ?_⟩
    have hd := (lipschitzWith_gaussianProfile.comp hg).dist_le_mul x y
    have hx := hgeq x
    have hy := hgeq y
    rw [hval] at hx hy
    have he : u.value t x - u.value t y =
        2 * C * (gaussianProfile (g x) - gaussianProfile (g y)) := by
      linear_combination hx - hy
    simp only [Function.comp_apply, Real.dist_eq] at hd
    rw [Real.dist_eq, he, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)

/-- **The forward heat flow from a time `s`, on a restriction to times `≥ s`** (the heat flows
`u_{i,t}`, `t ≥ t*`, of l.5668): `heatFlowOfInitial` on the restriction of `F` to `insert s J`,
read on `J`, for bounded measurable data `f` on the slice at `s`. -/
noncomputable def heatFlowFrom (F : MetricFlow.{u} I) (s : I) {J : Set ℝ} (hJI : J ⊆ I)
    (hsJ : ∀ t (ht : t ∈ J), s ≤ (⟨t, hJI ht⟩ : I)) (f : F.Slice s → ℝ) (hf : Measurable f)
    (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) : (F.restrict hJI).HeatFlow :=
  let hK : insert (s : ℝ) J ⊆ I := insert_subset s.2 hJI
  let v := heatFlowOfInitial (F.restrict hK) ⟨s, mem_insert _ _⟩
    (fun t => by
      rcases t.2 with h | h
      · exact le_of_eq (Subtype.ext h.symm)
      · exact hsJ t h) f hf C hb
  { value := fun t => v.value ⟨t, mem_insert_of_mem _ t.2⟩
    integrable := fun t r htr x => v.integrable ⟨t, mem_insert_of_mem _ t.2⟩
      ⟨r, mem_insert_of_mem _ r.2⟩ htr x
    reproduction := fun t r htr x => v.reproduction ⟨t, mem_insert_of_mem _ t.2⟩
      ⟨r, mem_insert_of_mem _ r.2⟩ htr x }

/-- The values of `heatFlowFrom`: the integral of the datum against the heat kernel to time
`s`. -/
theorem heatFlowFrom_value (F : MetricFlow.{u} I) (s : I) {J : Set ℝ} (hJI : J ⊆ I)
    (hsJ : ∀ t (ht : t ∈ J), s ≤ (⟨t, hJI ht⟩ : I)) (f : F.Slice s → ℝ) (hf : Measurable f)
    (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) (t : J) (x : F.Slice ⟨t, hJI t.2⟩) :
    (F.heatFlowFrom s hJI hsJ f hf C hb).value t x =
      ∫ y, f y ∂F.kernel s ⟨t, hJI t.2⟩ (hsJ t t.2) x :=
  rfl

/-- `heatFlowFrom` is bounded by the bound of its datum. -/
theorem abs_heatFlowFrom_value_le (F : MetricFlow.{u} I) (s : I) {J : Set ℝ} (hJI : J ⊆ I)
    (hsJ : ∀ t (ht : t ∈ J), s ≤ (⟨t, hJI ht⟩ : I)) (f : F.Slice s → ℝ) (hf : Measurable f)
    (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) (t : J) (x : F.Slice ⟨t, hJI t.2⟩) :
    |(F.heatFlowFrom s hJI hsJ f hf C hb).value t x| ≤ C := by
  have : IsProbabilityMeasure (F.kernel s ⟨t, hJI t.2⟩ (hsJ t t.2) x) :=
    (F.markov s ⟨t, hJI t.2⟩ (hsJ t t.2)).isProbabilityMeasure x
  rw [heatFlowFrom_value, ← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const
    (μ := F.kernel s ⟨t, hJI t.2⟩ (hsJ t t.2) x) (Filter.Eventually.of_forall hb)

/-- **A bounded Lipschitz extension through an isometry** (the repaired extension `u*` of the
proof of Claim 9.23.4(d), l.5665–5667): if `f : X → ℝ` is `K`-Lipschitz with `|f| ≤ C` and
`e : X → Z` is an isometry, there is a `K`-Lipschitz bounded continuous `G : Z → ℝ` with
`‖G‖ ≤ C` and `G ∘ e = f`. The McShane extension (`LipschitzWith.exists_extension_along_isometry`,
through `LipschitzOnWith.extend_real`; the printed infimal formula) is clamped to `[-C, C]`.
Without the clamp the extension is in general unbounded above, which is the gap in the printed
proof (TeX l.5665–5668). -/
theorem exists_boundedLipschitz_extension {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    {e : X → Z} (he : Isometry e) {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {C : ℝ}
    (hC : 0 ≤ C) (hfC : ∀ x, |f x| ≤ C) :
    ∃ G : Z →ᵇ ℝ, LipschitzWith K G ∧ ‖G‖ ≤ C ∧ ∀ x, G (e x) = f x := by
  obtain ⟨g, hg, hgx⟩ := hf.exists_extension_along_isometry e he
  have hL : LipschitzWith K fun z => max (-C) (min (g z) C) := (hg.min_const C).const_max (-C)
  have hb : ∀ z, ‖max (-C) (min (g z) C)‖ ≤ C := fun z => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hL.continuous C hb, hL,
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC hb, fun x => ?_⟩
  have hx := abs_le.mp (hfC x)
  change max (-C) (min (g (e x)) C) = f x
  rw [hgx x, min_eq_left hx.2, max_eq_right hx.1]

end Bamler.MetricFlow

/-! ### Bridges for classical solutions of the heat equation -/

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

/-- **From `IsHeatOn` on closed subintervals to the binders of the smooth heat-flow limit**
(`hu`, `hPDE` of `LocalFlowLimit.exists_heat_smooth_limit_of_le`): if `w` solves the heat
equation of the Levi-Civita family of `h` classically on every `[c, d] ⊆ (a, b)`, then `w` is
smooth on `(a, b) × N` and `∂_σ w = Δ_{h(σ)} w` there. Proof from the lead's R-TL consumer
(`hu_hPDE_of_isHeatOn`, the project notes), verbatim; the
unused `[T2Space N]` of that statement is dropped. -/
theorem contMDiffOn_hasDerivAt_of_isHeatOn (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (w : ℝ → N → ℝ) {a b : ℝ}
    (hw : ∀ c d (hcd : c ≤ d), a < c → d < b →
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily h) w) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w) (Ioo a b ×ˢ univ) ∧
      ∀ σ ∈ Ioo a b, ∀ x,
        HasDerivAt (fun σ' => w σ' x) (laplacian (LeviCivita (h σ)) (h σ) (w σ) x) σ := by
  constructor
  · intro z hz
    obtain ⟨c, hac, hcz⟩ := exists_between hz.1.1
    obtain ⟨d, hzd, hdb⟩ := exists_between hz.1.2
    have hj := (hw c d (hcz.trans hzd).le hac hdb).jointSmooth
    have hn : Ioo c d ×ˢ (univ : Set N) ∈ 𝓝 z := prod_mem_nhds (Ioo_mem_nhds hcz hzd) univ_mem
    exact (hj.contMDiffAt hn).contMDiffWithinAt
  · intro σ hσ x
    obtain ⟨c, hac, hcσ⟩ := exists_between hσ.1
    obtain ⟨d, hσd, hdb⟩ := exists_between hσ.2
    have he := (hw c d (hcσ.trans hσd).le hac hdb).equation σ ⟨hcσ, hσd⟩ x
    simp only [zero_mul, add_zero] at he
    exact he

/-- **The converse bridge**: smooth on `(a, b) × N` and solving the heat equation there gives
`IsHeatOn` on every closed `[c, d] ⊆ (a, b)`. -/
theorem isHeatOn_closed_of_contMDiffOn (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (w : ℝ → N → ℝ) {a b c d : ℝ} (hac : a < c) (hdb : d < b) (hcd : c ≤ d)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry w) (Ioo a b ×ˢ univ))
    (hpde : ∀ σ ∈ Ioo a b, ∀ x,
      HasDerivAt (fun σ' => w σ' x) (laplacian (LeviCivita (h σ)) (h σ) (w σ) x) σ) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily h) w := by
  have hsub : Icc c d ⊆ Ioo a b := Icc_subset_Ioo hac hdb
  have hopen : IsOpen (Ioo a b ×ˢ (univ : Set N)) := isOpen_Ioo.prod isOpen_univ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hw.mono (prod_mono (Ioo_subset_Icc_self.trans hsub) subset_rfl)
  · exact hw.continuousOn.mono (prod_mono hsub subset_rfl)
  · intro σ hσ x
    have hz : ((σ, x) : ℝ × N) ∈ Ioo a b ×ˢ (univ : Set N) := ⟨hsub hσ, mem_univ x⟩
    have hat := hw.contMDiffAt (hopen.mem_nhds hz)
    exact hat.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  · intro σ hσ x
    have he := hpde σ (hsub (Ioo_subset_Icc_self hσ)) x
    simp only [zero_mul, add_zero]
    exact he

/-- **Time translation of classical heat solutions** of a Levi-Civita family: if `w` solves the
heat equation of `h` on `[c' + a, d' + a]`, then `σ ↦ w (σ + a)` solves that of `σ ↦ h (σ + a)`
on `[c', d']`. The pattern of `isHeatOn_timeShift` (`HeatGradientEstimate`), stated for
`leviCivitaFamily` of a metric path on closed intervals rather than `flowG` of a `SolutionOn`. -/
theorem isHeatOn_closed_comp_add (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (w : ℝ → N → ℝ)
    {c d c' d' a : ℝ} (hcd : c ≤ d) (hcd' : c' ≤ d') (hc : c = c' + a) (hd : d = d' + a)
    (hw : IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily h) w) :
    IsHeatOn (RealTimeInterval.closed c' d' hcd') (leviCivitaFamily fun σ => h (σ + a))
      (fun σ => w (σ + a)) := by
  subst hc hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hφ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × N => (p.1 + a, p.2)) :=
      (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
    exact hw.jointSmooth.comp hφ.contMDiffOn fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  · have hφ : Continuous (fun p : ℝ × N => (p.1 + a, p.2)) := by fun_prop
    exact hw.jointCont.comp hφ.continuousOn fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  · intro σ hσ
    exact hw.sliceSmooth (σ + a) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  · intro σ hσ x
    have he := (hw.equation (σ + a) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ x).comp_add_const σ a
    simp only [zero_mul, add_zero] at he ⊢
    exact he

/-- **Time translation in the form `σ ↦ h (e σ)`** for a shift function with `e σ = σ + a`, so
that families written as `fun w => L.limit (w - T)` (such as `Realization.limitMetric`) are
matched syntactically (compare `isHeatOn_timeShift`, `HeatGradientEstimate`). -/
theorem isHeatOn_closed_comp_shift (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (w : ℝ → N → ℝ)
    (e : ℝ → ℝ) (a : ℝ) (he : ∀ σ, e σ = σ + a) {c d c' d' : ℝ} (hcd : c ≤ d) (hcd' : c' ≤ d')
    (hc : c = c' + a) (hd : d = d' + a)
    (hw : IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily h) w) :
    IsHeatOn (RealTimeInterval.closed c' d' hcd') (leviCivitaFamily fun σ => h (e σ))
      (fun σ => w (e σ)) := by
  obtain rfl : e = fun σ => σ + a := funext he
  exact isHeatOn_closed_comp_add h w hcd hcd' hc hd hw

end RicciFlow.Analysis.Heat.SmoothKernel

/-! ### The space-time heat flow from `t*` and the limit read on `M'` -/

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

/-- **The space-time heat flow from `t*` of a datum `G` on `Z_{t*}`, read on `X^o`** (the heat
flows `u_{i,t}` of l.5668, with the datum `G ∘ φ^o_{t*}`): at `z` with `t* ≤ t(z)`, if `t*` is
embedded for `X^o`, the value is `∫ G ∘ φ^o_{t*} dν^o_{z; t*}`; otherwise it is `0`. It is
indexed by the pair `o` (not by a chart), so that statements about it transport along
identifications of charts. -/
noncomputable def spaceTimeHeat (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    {tStar : ℝ} (hA : tStar ∈ A) (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ) (o : Option ℕ)
    (z : (P o).flow.SpaceTime) : ℝ :=
  open scoped Classical in
  if h : tStar ∈ C.times o ∧ tStar ≤ (z.time : ℝ) then
    ∫ y, G (C.embedding o ⟨tStar, h.1⟩ y)
      ∂(P o).flow.kernel ⟨tStar, C.subset_domain o h.1⟩ z.time h.2 z.point
  else 0

/-- The value of `spaceTimeHeat` after `t*` when `t*` is embedded for `X^o`. -/
theorem spaceTimeHeat_of_mem {tStar : ℝ} (hA : tStar ∈ A) (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ)
    {o : Option ℕ} (hc : tStar ∈ C.times o) (z : (P o).flow.SpaceTime)
    (hz : tStar ≤ (z.time : ℝ)) :
    spaceTimeHeat C hA G o z = ∫ y, G (C.embedding o ⟨tStar, hc⟩ y)
      ∂(P o).flow.kernel ⟨tStar, C.subset_domain o hc⟩ z.time hz z.point := by
  unfold spaceTimeHeat
  exact dite_eq_left ⟨hc, hz⟩

/-- `|spaceTimeHeat| ≤ ‖G‖`. -/
theorem abs_spaceTimeHeat_le {tStar : ℝ} (hA : tStar ∈ A) (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ)
    (o : Option ℕ) (z : (P o).flow.SpaceTime) : |spaceTimeHeat C hA G o z| ≤ ‖G‖ := by
  unfold spaceTimeHeat
  split_ifs with h
  · rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const
      (μ := (P o).flow.kernel ⟨tStar, C.subset_domain o h.1⟩ z.time h.2 z.point)
      (Filter.Eventually.of_forall fun y => G.norm_coe_le_norm (C.embedding o ⟨tStar, h.1⟩ y))
  · simp

/-- **On `X^∞`, `spaceTimeHeat` is the heat flow with the datum** (the last equality of the
display of l.5672–5678): if `u` is a heat flow of `X^∞` over `J'` and `G ∘ φ^∞_{t*} = u_{t*}`,
then `spaceTimeHeat` at `(w, x)`, `t* ≤ w ∈ J'`, is `u_w(x)` (the reproduction law). -/
theorem spaceTimeHeat_none_eq {J' : Set ℝ} (hJ' : J' ⊆ (P none).times)
    (u : ((P none).flow.restrict hJ').HeatFlow)
    {tStar : ℝ} (htJ : tStar ∈ J') (hc : tStar ∈ C.times none) (hA : tStar ∈ A)
    (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ)
    (hG : ∀ y, G (C.embedding none ⟨tStar, hc⟩ y) = u.value ⟨tStar, htJ⟩ y)
    {w : ℝ} (hwJ : w ∈ J') (htw : tStar ≤ w) (x : (P none).flow.Slice ⟨w, hJ' hwJ⟩) :
    spaceTimeHeat C hA G none ⟨⟨w, hJ' hwJ⟩, x⟩ = u.value ⟨w, hwJ⟩ x := by
  rw [spaceTimeHeat_of_mem hA G hc _ htw, u.reproduction ⟨tStar, htJ⟩ ⟨w, hwJ⟩ htw x]
  exact integral_congr_ae (ae_of_all _ fun y => hG y)

/-- **`spaceTimeHeat` is a bounded heat flow after `t*`**: on any `J ⊆ [t*, ∞)` in the times of
`X^o` it is the value of a heat flow of `X^o|J` bounded by `‖G‖` (`heatFlowFrom` when `t*` is
embedded for `X^o`, the zero flow otherwise). -/
theorem spaceTimeHeat_heatFlow {tStar : ℝ} (hA : tStar ∈ A) (G : C.Space ⟨tStar, hA⟩ →ᵇ ℝ)
    (o : Option ℕ) {J' : Set ℝ} (hJ' : J' ⊆ (P o).times) (htJ : ∀ w ∈ J', tStar ≤ w) :
    ∃ U : ((P o).flow.restrict hJ').HeatFlow, (∀ w y, |U.value w y| ≤ ‖G‖) ∧
      ∀ w y, U.value w y = spaceTimeHeat C hA G o ⟨⟨w, hJ' w.2⟩, y⟩ := by
  by_cases hc : tStar ∈ C.times o
  · refine ⟨(P o).flow.heatFlowFrom ⟨tStar, C.subset_domain o hc⟩ hJ' (fun w hw => htJ w hw)
      (fun y => G (C.embedding o ⟨tStar, hc⟩ y))
      (G.continuous.measurable.comp (C.measurable_embedding o _)) ‖G‖
      (fun y => G.norm_coe_le_norm _), fun w y => abs_heatFlowFrom_value_le (P o).flow
        ⟨tStar, C.subset_domain o hc⟩ hJ' _ _ _ _ _ w y, fun w y => ?_⟩
    rw [spaceTimeHeat_of_mem hA G hc _ (htJ w w.2)]
    rfl
  · refine ⟨HeatFlow.const _ 0, fun w y => by simp, fun w y => ?_⟩
    unfold spaceTimeHeat
    rw [dite_eq_right fun h => hc h.1]
    rfl

namespace Realization

/-- **The limit solution read on `M'`** (the last step of the proof of Claim 9.23.8(b)): if `V`
is smooth on `(t₀, t) × domain` and solves the heat equation of the limit flow there, then every
`v` equal to `(w, y) ↦ V(w - t(x_∞), y)` on `[c, d] × M'`, with `[c, d] - t(x_∞) ⊆ (t₀, t)`,
solves the heat equation of `g'|M'` classically on `[c, d]` (the converse bridge, the time shift
by `-t(x_∞)`, the transfer along `Subtype.val : M' → domain` and the congruence on `[c, d]`). -/
theorem isHeatOn_of_limit (D : Realization P C J H L τ xInf xs) {t₀ : ℝ} {V : ℝ × L.Q → ℝ}
    (hV : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ V (Ioo t₀ t ×ˢ (L.domain : Set L.Q)))
    (hpde : ∀ σ ∈ Ioo t₀ t, ∀ x : L.domain,
      HasDerivAt (fun σ' => V (σ', x.val))
        (laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => V (σ, z.val)) x) σ)
    {c d : ℝ} (hcd : c ≤ d) (hc : t₀ < c - xInf.time) (hd : d - xInf.time < t)
    (v : ℝ → D.spaceOpens → ℝ)
    (hv : ∀ w ∈ Icc c d, ∀ z : D.spaceOpens, v w z = V (w - xInf.time, (z.1 : L.domain).val)) :
    IsHeatOn (RealTimeInterval.closed c d hcd)
      (leviCivitaFamily fun w => (D.limitMetric w).restrictOpen D.spaceOpens) v := by
  have hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun σ (z : L.domain) => V (σ, z.val)) (Ioo t₀ t ×ˢ univ) := by
    have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun q : ℝ × L.domain => (q.1, (q.2 : L.Q))) (Ioo t₀ t ×ˢ univ) :=
      contMDiffOn_fst.prodMk (contMDiff_subtype_val.comp_contMDiffOn contMDiffOn_snd)
    exact hV.comp hmap fun q hq => ⟨hq.1, q.2.2⟩
  have h1 := isHeatOn_closed_of_contMDiffOn L.limit (fun σ (z : L.domain) => V (σ, z.val))
    hc hd (by linarith) hsmooth hpde
  have h2 := isHeatOn_closed_comp_shift L.limit _ (fun σ => σ - (xInf.time : ℝ))
    (-(xInf.time : ℝ)) (fun σ => sub_eq_add_neg σ _) (by linarith) hcd (by ring) (by ring) h1
  have h3 := IsHeatOn.comp_isLocalDiffeomorph
    (g := fun w => (D.limitMetric w).restrictOpen D.spaceOpens)
    (χ := (Subtype.val : D.spaceOpens → L.domain)) h2
    (isLocalDiffeomorph_subtype_val D.spaceOpens) fun r _ a v₁ v₂ => by
      rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
      rfl
  exact isHeatOn_congr_closed h3 fun w hw => funext fun z => (hv w hw z).symm

end Realization

namespace KernelExtension

/-- **Continuity of `w ↦ u_w(φ_{∞,w}(p))` along sequences of times** (Proposition 3.34(f_new),
`HeatFlow.continuous_restricted_of_bounded_interval`, composed with the continuity of `φ_∞`,
Claim 9.23.7(a), `KernelExtension.continuous_toSpaceTime`): for a bounded heat flow `u` of `X^∞`
over a left-open order-connected `J'` in the window, if `σ k → w` in `J'` then
`u_{σ k}(φ_{∞, σ k}(p)) → u_w(φ_{∞,w}(p))`. -/
theorem tendsto_value_map (X : KernelExtension Φ Cs) {J' : Set ℝ} (hJ : J' ⊆ Ioo D.lo D.hi)
    (hord : J'.OrdConnected) (hleft : ∀ t ∈ J', ∃ s ∈ J', s < t)
    (u : ((P none).flow.restrict (hJ.trans D.times_none)).HeatFlow) {B : ℝ}
    (hB : ∀ t y, |u.value t y| ≤ B) (p : D.space) {w : ℝ} (hw : w ∈ J') {σ : ℕ → ℝ}
    (hσ : ∀ k, σ k ∈ J') (hlim : Tendsto σ atTop (𝓝 w)) :
    Tendsto (fun k => u.value ⟨σ k, hσ k⟩ (X.map (σ k) (hJ (hσ k)) p)) atTop
      (𝓝 (u.value ⟨w, hw⟩ (X.map w (hJ hw) p))) := by
  have : NoMinOrder J' := ⟨fun a => by
    obtain ⟨s', hs', hlt⟩ := hleft a a.2
    exact ⟨⟨s', hs'⟩, hlt⟩⟩
  have hcont := HeatFlow.continuous_restricted_of_bounded_interval (P none).flow
    (hJ.trans D.times_none) hord u B fun r y => (Real.norm_eq_abs _).trans_le (hB r y)
  have hq : Tendsto (fun k => ((p, ⟨σ k, hJ (hσ k)⟩) : D.space × Ioo D.lo D.hi)) atTop
      (𝓝 (p, ⟨w, hJ hw⟩)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_subtype_rng.2 hlim)
  have hx : Tendsto (fun k => (⟨X.toSpaceTime (p, ⟨σ k, hJ (hσ k)⟩), hσ k⟩ :
      {x : (P none).flow.SpaceTime // (x.time : ℝ) ∈ J'})) atTop
      (𝓝 ⟨X.toSpaceTime (p, ⟨w, hJ hw⟩), hw⟩) :=
    tendsto_subtype_rng.2 ((X.continuous_toSpaceTime.tendsto _).comp hq)
  exact (hcont.tendsto _).comp hx

end KernelExtension

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end

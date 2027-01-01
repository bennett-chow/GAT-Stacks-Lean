/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitConjugateChart
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas
import RicciFlow.Bamler.MetricFlow.ConvergenceChartKernelPairAll

/-!
# Theorem 9.21(f) in pointwise form at `R*` (Claim 9.24.1(c), identification step)

Bamler, *Compactness theory of the space of super Ricci flows*, Theorem 9.24, Claim 9.24.1(c)
(TeX l.6244–6252; its proof, l.6259–6260: by Theorem 9.21(f) and Claim 9.24.1(b), `ṽ_i ∘ ψ′_i`
converges to `ṽ ∘ χ`). Lane B4c (kernel path), step B4c.2 of scout S-924C's plan (refining S-924B
§2 "B4", step 4).

## Main results

- `density_tendsto_of_pointConvergesWithin` (B4c.2): for conjugate heat flows `μ^o` before `T o`
  converging within the correspondence on compacts, with nonnegative chart densities `v^o`, and
  points `y_n → z` within the correspondence, where `z ∈ R*` lies before `T∞` and below a later
  time of `I^∞`: `v^n(y_n) → v^∞(z)`. This is the pointwise form of Theorem 9.21(f) at `R*` that
  Claim 9.24.1(c) uses; no stage is involved.
- `Correspondence.ConjugateFlowConvergesWithinOnCompacts.comp_strictMono`: Definition 6.7 on
  compacts passes to subsequences.
- `Correspondence.PointConvergesWithin.reindex_congr`: Definition 6.10 depends on the index map
  only through its values (the transport between `(C.reindex f).reindex g` and `C.reindex (f ∘ g)`
  that `Option.map κ ∘ Option.map κ' = Option.map (κ ∘ κ')` needs; the analogue of the public
  `ConvergesIff.reindex_congr`).

## Proof of B4c.2

By the subsequence principle it suffices to find, along every strictly increasing `ρ`, a further
subsequence along which the convergence holds. Theorem 9.21 in atlas form
(`thm921_atlas_of_setting`) gives `ns` and atlas members along `ρ ∘ ns` covering
`R* ∩ {t < some time of I^∞}`, so `z = K.lim(p, t)` for one member `K`, and `t` is an interior
chart time (`ConvergenceChart.mem_interior_times`). The chartwise (c) (`convergesIff_self`) turns
`y_{ρ ns n} → z` into chart coordinates `q n → (p, t)`; the chartwise (f) (`conjugateTendsto_self`)
gives locally uniform convergence of the read-outs on `{interior ∧ t < T∞}`; the limit read-out is
continuous at `(t, p)` (`RegularChart.continuousAt_pullFun_of_isChartDensityBefore`, B4c.0d), and
`TendstoLocallyUniformlyOn.tendsto_comp` concludes. V-9 (`project notes
the project notes`): the domain is `t < T∞` (Claim 4(f)) and below a later time of `I^∞`
(Claim 2).

## Labels

`density_tendsto_of_pointConvergesWithin` is **C given** its hypotheses: Theorem 9.21(f) read at
the points of `R*` (the printed "on `R*`") on V-9's corrected domain `t < T∞`, below a later time
of `I^∞`, in the atlas form of the owner's decision (2026-11-01). The two reindexing lemmas are
**P**. Plan: S-924C §1.1–1.2, on S-924B's B4 plan.
-/

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.Correspondence

variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

/-- **Definition 6.7 on compacts passes to subsequences** (Theorem 9.24, Claim 9.24.1(c),
TeX l.6259, applied along the subsequences of Theorem 9.21's atlas; S-924C step B4c.2 on S-924B's
B4 plan): if conjugate heat flows converge within `C` on compact time-intervals, so do their
restrictions to the subsequence `κ`, within the reindexed correspondence, with the same retained
set (`ConjugateFlowConvergesWithin.comp_strictMono` on each interval). V-9 (Claim 4(f)): the
flows live before their terminal times `T o`, which are reindexed with them. -/
theorem ConjugateFlowConvergesWithinOnCompacts.comp_strictMono {C : Correspondence.{u, v} F A}
    {S : Option ℕ → Set ℝ} {hS : ∀ o, S o ⊆ I o}
    {μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow} {J₀ : Set ℝ}
    (h : C.ConjugateFlowConvergesWithinOnCompacts S hS μ J₀) {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    (C.reindex (Option.map κ)).ConjugateFlowConvergesWithinOnCompacts (fun o => S (o.map κ))
      (fun o => hS (o.map κ)) (fun o => μ (o.map κ)) J₀ :=
  fun a b hab => (h a b hab).comp_strictMono hκ

/-- **Definition 6.10 depends on the index map only through its values** (Theorem 9.24,
Claim 9.24.1(b), (c), TeX l.6250–6251, 6259, whose subsequences compose; S-924C step B4c.2 on
S-924B's B4 plan): within-convergence of a family of space-time points in `C.reindex f` transports
to `C.reindex g` along `f = g`, for heterogeneously equal families (as the public
`ConvergesIff.reindex_congr`; e.g. `f = Option.map κ ∘ Option.map κ'`,
`g = Option.map (κ ∘ κ')`). V-9: no correction bears on this transport (bookkeeping only). -/
theorem PointConvergesWithin.reindex_congr {C : Correspondence.{u, v} F A}
    {f g : Option ℕ → Option ℕ} (hfg : f = g) {X : ∀ o, (F (f o)).SpaceTime}
    {Y : ∀ o, (F (g o)).SpaceTime} (hXY : HEq X Y) {J₀ : Set ℝ}
    (h : (C.reindex f).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J₀) :
    (C.reindex g).PointConvergesWithin (fun o => (Y o).time) (fun o => (Y o).point) J₀ := by
  subst hfg
  obtain rfl := eq_of_heq hXY
  exact h

end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlow.SmoothConvergence

open MetricFlow.Correspondence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **B4c.2: Theorem 9.21(f) in pointwise form at `R*`** (Theorem 9.24, Claim 9.24.1(c), TeX
l.6259–6260; S-924C step B4c.2 on S-924B's B4 plan). For conjugate heat flows `μ^o` before `T o`,
`T n → T∞`, converging within `C` on compacts, with nonnegative chart densities `v^o`
(`IsChartDensityBefore`), and points `y_n → z` within `C`, where `z ∈ R*`, `t(z) < T∞` and `t(z)`
lies below a time of `I^∞`: `v^n(y_n) → v^∞(z)`. Along every subsequence, an atlas member of
Theorem 9.21 at `z` (`thm921_atlas_of_setting`) reads the points in chart coordinates converging to
those of `z` (chartwise (c)) and the densities as a locally uniformly convergent family (chartwise
(f)), whose limit is continuous at `z` (B4c.0d). Label **C given** its hypotheses (V-9 Claims 2,
4(f): the domain `t < T∞`, below a later time of `I^∞`). -/
theorem density_tendsto_of_pointConvergesWithin {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (T : Option ℕ → ℝ)
    (hT : Tendsto (fun n => T (some n)) atTop (𝓝 (T none)))
    (μ : ∀ o, ((P o).flow.restrict
      (inter_subset_left : (P o).times ∩ Iio (T o) ⊆ (P o).times)).ConjugateHeatFlow)
    (v : ∀ o, (P o).flow.SpaceTime → ℝ) (hv0 : ∀ o z, 0 ≤ v o z)
    (hμ : C.ConjugateFlowConvergesWithinOnCompacts (fun o => (P o).times ∩ Iio (T o))
      (fun _ => inter_subset_left) μ J)
    (hv : ∀ o, IsChartDensityBefore (P o).flow (T o) (μ o) (v o))
    (z : (P none).flow.SpaceTime) (hz : z ∈ smoothSet C J hI hIn hcompat)
    (hzT : (z.time : ℝ) < T none) (hlater : ∃ s ∈ I none, (z.time : ℝ) < s)
    (ys : ∀ n, (P (some n)).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (extend z ys o).time)
      (fun o => (extend z ys o).point) J) :
    Tendsto (fun n => v (some n) (ys n)) atTop (𝓝 (v none z)) := by
  by_contra hne
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hne
  obtain ⟨ρ, hρ, hρU⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨ns, hns, ι, -, K, hcov, -⟩ := thm921_atlas_of_setting hS hI hIn hcompat ρ hρ
  have hκ : StrictMono (ρ ∘ ns) := hρ.comp hns
  have hmem : z ∈ ⋃ α, range (K α).lim.toSpaceTime := by
    rw [hcov]
    exact ⟨hz, hlater⟩
  obtain ⟨α, ⟨p, t⟩, rfl⟩ := mem_iUnion.1 hmem
  obtain ⟨s, hsI, hts⟩ := hlater
  have hint : (t : ℝ) ∈ interior (K α).lim.times :=
    (K α).mem_interior_times (hS.comp_strictMono hκ) p t.2 (hS.fullyDefined none hsI) hts
  have hconvκ := (pointConvergesWithin_congr (extend_comp (ρ ∘ ns) _ ys) J).1
    (hconv.comp_strictMono hκ)
  obtain ⟨q, hq, hqt⟩ := ((K α).convergesIff_self p t fun n => ys (ρ (ns n))).1 hconvκ
  have hCT := (K α).conjugateTendsto_self (fun o => T (o.map (ρ ∘ ns)))
    (hT.comp hκ.tendsto_atTop) (fun o => μ (o.map (ρ ∘ ns))) (fun o => v (o.map (ρ ∘ ns))) J
    (hμ.comp_strictMono hκ) fun o => hv (o.map (ρ ∘ ns))
  have hSo : IsOpen {w : ℝ × (K α).lim.Carrier | w.1 ∈ interior (K α).lim.times ∧ w.1 < T none} :=
    (isOpen_interior.preimage continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hx : ((t : ℝ), p) ∈ {w : ℝ × (K α).lim.Carrier |
      w.1 ∈ interior (K α).lim.times ∧ w.1 < T none} := ⟨hint, hzT⟩
  have h1 : Tendsto (fun n => ((q n).2, (q n).1)) atTop (𝓝 ((t : ℝ), p)) :=
    (continuous_swap.tendsto (p, (t : ℝ))).comp hqt
  have hlim := hCT.1.tendsto_comp (RegularChart.continuousAt_pullFun_of_isChartDensityBefore
    (hI none) (μ none) (v none) (hv0 none) (hv none) (K α).lim hint hzT).continuousWithinAt hx
    (tendsto_nhdsWithin_iff.2 ⟨h1, h1.eventually (hSo.mem_nhds hx)⟩)
  have hval :
      pullFun (K α).lim id (v none) ((t : ℝ), p) = v none ((K α).lim.toSpaceTime (p, t)) := by
    dsimp only [pullFun]
    rewrite [dite_eq_left t.2]
    rfl
  have hsub : Tendsto (fun n => v (some (ρ (ns n))) (ys (ρ (ns n)))) atTop
      (𝓝 (v none ((K α).lim.toSpaceTime (p, t)))) := by
    rewrite [← hval]
    refine hlim.congr' ?_
    filter_upwards [hq] with n hn'
    obtain ⟨hn, -, heq⟩ := hn'
    dsimp only [pullFun]
    rewrite [dite_eq_left hn]
    exact congrArg (v (some (ρ (ns n)))) heq
  obtain ⟨n, hn⟩ := (hsub.eventually_mem hU).exists
  exact hρU (ns n) hn

end Bamler.MetricFlow.SmoothConvergence

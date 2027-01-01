/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomain
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses

/-!
# The domain clause of Theorem 9.21 below `sup I^∞` from bounded uniform charts (lane L-DOM)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4:
the domain clause of Theorem 9.21 (`Thm_smooth_convergence`) in atlas form, "`R*` is open and
`R* ⊆ R^∞`", locally below `sup I^∞` (V-9), by scout S-DOM's route A′.

The export of Lemma 9.23 (Air's `lemma923_chart_uniform_bounded`, not proved here) gives, at a
point `x_∞` of `R*` below a time of `I^∞`, that `x_∞ ∈ R^∞` and the **bounded uniform chart
clause** `UniformBoundedChartAt`: F0's uniform chart clause `UniformChartAt` together with one scale
`ρ > 0`, independent of the subsequence, at which every member has the one-chart bounds of
Definition 9.20 (`ChartFlow.Bounds`) at stage points near every point of a neighbourhood `W`
(`ConvergenceChart.StageBoundsOn`). Points converging within the correspondence to a point of `W`
are stage chart points near the limit coordinates (placement), so lane G2
(`regularClauses_of_bounds`) gives Definition 9.20's clauses there at scale `ρ/2`, uniformly in
the subsequence. P-DOU's `isSmoothAt_of_forall_subseq_eventually` then puts `W ∩ U` into `R*`.

## Definitions (label D: hypotheses of the export, as agreed with Air)

- `ConvergenceChart.StageBoundsOn`, `UniformBoundedChartAt` (scout S-DOM's probe, verbatim).
- `StageBoundsOnData` (Air's request for UC-H and UC-G): `StageBoundsOn` for a bare triple of a
  limit chart, stage charts and spatial maps; `ConvergenceChart.stageBoundsOn_iff_data` (P) says
  that `StageBoundsOn` is `StageBoundsOnData` of the member's own triple (`Iff.rfl`).

## Main results

- `UniformBoundedChartAt.toUniformChartAt` (P): the bounded clause forgets to `UniformChartAt`.
- `ConvergenceChart.exists_coords_of_pointConvergesWithin` (P, **placement**).
- `UniformBoundedChartAt.forall_subseq_clauses` (P): P-DOU's hypothesis `hG` of Definition 9.20
  at full-sequence points, uniformly in the subsequence.
- `UniformBoundedChartAt.exists_open_subset_smoothSet` (C given its hypotheses): the replacement
  for scout S-L9's `domain_of_uniform`, with the same conclusion.
- `domain_below_of_export`, `uniformChartAt_of_export`, `a1_open_of_export` (C given the
  export's conclusion `hexp`): the consumer shapes of S-DOM's probe, with the export taken as the
  hypothesis `hexp` (its statement with Air's proof abstracted), so that
  `lemma923_chart_uniform_bounded hS hI hIn hcompat` can be passed for `hexp` once it exists.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

attribute [local instance] borelOf

variable {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
  (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ)

variable {P C J}

/-! ## The export predicate (the route A′ contract with Air) -/

/-- **Uniform stage bounds of an atlas member on `W` at scale `ρ`** (Definition 9.20's chart
bounds `ChartFlow.Bounds`, for the export of Lemma 9.23 to Theorem 9.21; scout S-DOM, route A′):
for every chart point `(p, t)` of the limit chart mapped into `W` there is `α > 0` such that, for
stage chart coordinates `(q, s)` near `(p, t)` and large `k`, the stage chart flow at
`(toCarrier k q, s)` has the bounds of Definition 9.20 at scale `ρ` with volume bound `α`, and the
window `[s - ρ², s + ρ²]` lies in the open times of the stage chart. `α` may depend on `(p, t)` and
on the member; `ρ` may not. Label D (a hypothesis of the export). -/
def ConvergenceChart.StageBoundsOn (K : ConvergenceChart P C J) (W : Set (P none).flow.SpaceTime)
    (ρ : ℝ) : Prop :=
  ∀ (p : K.lim.Carrier) (t : K.lim.times), K.lim.toSpaceTime (p, t) ∈ W → ∃ α : ℝ, 0 < α ∧
    ∀ᶠ y in 𝓝 (p, (t : ℝ)) ×ˢ (atTop : Filter ℕ),
      ((K.chart y.2).toChartFlow (K.toCarrier y.2 y.1.1) y.1.2).Bounds ρ α ∧
        Icc (y.1.2 - ρ ^ 2) (y.1.2 + ρ ^ 2) ⊆ (K.chart y.2).openTimes

variable (P) in
/-- **Data form of `ConvergenceChart.StageBoundsOn`** (Definition 9.20's chart bounds for the
export of Lemma 9.23 to Theorem 9.21; scout S-DOM, route A′; for Air's UC-H and UC-G): the same
condition for a limit chart `lim`, stage charts `chart` and spatial maps `toCarrier`, without the
other fields of an atlas member. Label D. -/
def StageBoundsOnData (lim : (P none).flow.RegularChart)
    (chart : ∀ n : ℕ, (P (some n)).flow.RegularChart)
    (toCarrier : ∀ n : ℕ, lim.Carrier → (chart n).Carrier) (W : Set (P none).flow.SpaceTime)
    (ρ : ℝ) : Prop :=
  ∀ (p : lim.Carrier) (t : lim.times), lim.toSpaceTime (p, t) ∈ W → ∃ α : ℝ, 0 < α ∧
    ∀ᶠ y in 𝓝 (p, (t : ℝ)) ×ˢ (atTop : Filter ℕ),
      ((chart y.2).toChartFlow (toCarrier y.2 y.1.1) y.1.2).Bounds ρ α ∧
        Icc (y.1.2 - ρ ^ 2) (y.1.2 + ρ ^ 2) ⊆ (chart y.2).openTimes

/-- `StageBoundsOn` is its data form for the member's own triple, definitionally (Definition
9.20's chart bounds, Theorem 9.21; scout S-DOM, route A′; for Air's UC-H and UC-G). Label P. -/
theorem ConvergenceChart.stageBoundsOn_iff_data (K : ConvergenceChart P C J)
    (W : Set (P none).flow.SpaceTime) (ρ : ℝ) :
    K.StageBoundsOn W ρ ↔ StageBoundsOnData P K.lim K.chart K.toCarrier W ρ :=
  Iff.rfl

variable (P C J) in
/-- **The bounded uniform chart clause at `x_∞`** (Lemma 9.23's export to Theorem 9.21; scout
S-DOM, route A′): F0's `UniformChartAt` with, in addition, one scale `ρ > 0` independent of the
subsequence at which every member has uniform stage bounds on `W`
(`ConvergenceChart.StageBoundsOn`, Definition 9.20's chart bounds). Label D (the conclusion of
Air's export, a hypothesis here). -/
def UniformBoundedChartAt (xInf : (P none).flow.SpaceTime) : Prop :=
  ∃ W ∈ 𝓝 xInf, ∃ ρ : ℝ, 0 < ρ ∧ ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
    ∃ K : ConvergenceChart (fun o => P (o.map (σ ∘ ns))) (C.reindex (Option.map (σ ∘ ns))) J,
      W ⊆ range K.lim.toSpaceTime ∧
        (∀ z ∈ range K.lim.toSpaceTime, ∃ s ∈ I none, (z.time : ℝ) < s) ∧ K.StageBoundsOn W ρ

/-- **The bounded clause forgets to `UniformChartAt`** (Theorem 9.21 in atlas form; scout S-DOM,
route A′): it feeds the hypothesis `huni` of the atlas form of Theorem 9.21. -/
theorem UniformBoundedChartAt.toUniformChartAt {xInf : (P none).flow.SpaceTime}
    (h : UniformBoundedChartAt P C J xInf) : UniformChartAt P C J xInf := by
  obtain ⟨W, hW, _, -, hmem⟩ := h
  refine ⟨W, hW, fun σ hσ => ?_⟩
  obtain ⟨ns, hns, K, hWK, hlt, -⟩ := hmem σ hσ
  exact ⟨ns, hns, K, hWK, hlt⟩

/-! ## Placement -/

/-- **Placement** (Definition 9.20 and Theorem 9.21; scout S-DOM, route A′, from F0's
`ConvergenceChart.convergesIff_self`): points converging within `C` to a point of the member's
image are, for large `n`, stage chart points over limit chart coordinates converging to the limit
coordinates. -/
theorem ConvergenceChart.exists_coords_of_pointConvergesWithin (K : ConvergenceChart P C J)
    (p : K.lim.Carrier) (t : K.lim.times) (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (extend (K.lim.toSpaceTime (p, t)) xs o).time)
      (fun o => (extend (K.lim.toSpaceTime (p, t)) xs o).point) J) :
    ∃ q : ℕ → K.lim.Carrier × ℝ, (∀ᶠ n in atTop, ∃ h : (q n).2 ∈ (K.chart n).times,
        (q n).2 ∈ K.lim.times ∧
          (K.chart n).toSpaceTime (K.toCarrier n (q n).1, ⟨(q n).2, h⟩) = xs n) ∧
      Tendsto q atTop (𝓝 (p, (t : ℝ))) :=
  (K.convergesIff_self p t xs).1 hx

/-! ## Definition 9.20 at full-sequence points, uniformly in the subsequence -/

/-- **Definition 9.20 at full-sequence points, uniformly in `σ`** (P-DOU's hypothesis `hG` for
Theorem 9.21; scout S-DOM, route A′): from the bounded uniform chart clause, one `W ∈ 𝓝 x_∞` and
one scale `r` such that for every `z ∈ W`, every sequence `x → z` within `C` and every subsequence
`σ`, a further subsequence satisfies the eventual clauses of Definition 9.20 at scale `r` with
positive `liminf` volume. Placement and G2 (`regularClauses_of_bounds`) at scale `r = ρ/2`. -/
theorem UniformBoundedChartAt.forall_subseq_clauses (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
    {xInf : (P none).flow.SpaceTime} (h : UniformBoundedChartAt P C J xInf) :
    ∃ W ∈ 𝓝 xInf, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ W, ∀ x : ∀ n : ℕ, (P (some n)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend z x o).time) (fun o => (extend z x o).point) J →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
        (∀ᶠ k in atTop, x (σ (τ k)) ∈ (P (some (σ (τ k)))).flow.regularPart ∧
          RegularUnscathed hI hIn hcompat (some (σ (τ k))) (x (σ (τ k))) r ∧
          RegularCurvatureBound hI hIn hcompat (some (σ (τ k))) (x (σ (τ k))) r) ∧
        0 < liminf (fun k => regularBallVolume hI hIn hcompat (some (σ (τ k))) (x (σ (τ k))) r)
          atTop := by
  obtain ⟨W, hW, ρ, hρ, hmem⟩ := h
  refine ⟨W, hW, ρ / 2, half_pos hρ, fun z hz x hx σ hσ => ?_⟩
  obtain ⟨ns, hns, K, hWK, -, hB⟩ := hmem σ hσ
  have hκ : StrictMono (σ ∘ ns) := hσ.comp hns
  obtain ⟨⟨p, t⟩, rfl⟩ := hWK hz
  obtain ⟨α, hα, hev⟩ := hB p t hz
  have hxκ :=
    (pointConvergesWithin_congr (extend_comp (σ ∘ ns) (K.lim.toSpaceTime (p, t)) x) J).mp
      (hx.comp_strictMono hκ)
  obtain ⟨q, hqev, hq⟩ := K.exists_coords_of_pointConvergesWithin p t _ hxκ
  have hall : ∀ᶠ k in atTop, (x (σ (ns k)) ∈ (P (some (σ (ns k)))).flow.regularPart ∧
      RegularUnscathed hI hIn hcompat (some (σ (ns k))) (x (σ (ns k))) (ρ / 2) ∧
      RegularCurvatureBound hI hIn hcompat (some (σ (ns k))) (x (σ (ns k))) (ρ / 2)) ∧
      ENNReal.ofReal α ≤
        regularBallVolume hI hIn hcompat (some (σ (ns k))) (x (σ (ns k))) (ρ / 2) := by
    filter_upwards [hqev, (hq.prodMk tendsto_id).eventually hev] with k hk hbk
    obtain ⟨hks, -, hxk⟩ := hk
    have hG := regularClauses_of_bounds hI hIn hcompat (K.chart k) (K.toCarrier k (q k).1) hks
      hρ hbk.1 hbk.2
    rw [hxk] at hG
    exact ⟨⟨hG.1, hG.2.1, hG.2.2.1⟩, hG.2.2.2⟩
  refine ⟨ns, hns, hall.mono fun k hk => hk.1, ?_⟩
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 hα)
    (le_liminf_of_le (by isBoundedDefault) (hall.mono fun k hk => hk.2))

/-! ## The replacement for scout S-L9's `domain_of_uniform` -/

/-- **The domain clause of Theorem 9.21 below `sup I^∞`, from the bounded uniform chart clause**
(scout S-DOM, route A′): scout S-L9's `domain_of_uniform` with `hlt` dropped (every point of the
member's image lies below a time of `I^∞`), `x_∞ ∈ R^∞` added and `UniformChartAt` replaced by
`UniformBoundedChartAt`; the conclusion is S-L9's verbatim. `U` is P-DOU's open set of
`UniformChartAt.exists_isOpen_subset_regularPart`, cut down to the interior of `W`, and Definition
9.20 holds at its points by `forall_subseq_clauses` and `isSmoothAt_of_forall_subseq_eventually`.
Label C given its hypotheses. -/
theorem UniformBoundedChartAt.exists_open_subset_smoothSet {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (xInf : (P none).flow.SpaceTime)
    (hx : IsSmoothAt C J hI hIn hcompat xInf) (hreg : xInf ∈ (P none).flow.regularPart)
    (huni : UniformBoundedChartAt P C J xInf) :
    xInf ∈ (P none).flow.regularPart ∧
      ∃ U : Set (P none).flow.SpaceTime, IsOpen U ∧ xInf ∈ U ∧
        U ⊆ (P none).flow.regularPart ∧ U ⊆ smoothSet C J hI hIn hcompat ∧
        ∀ z ∈ U, ∃ s ∈ I none, (z.time : ℝ) < s := by
  obtain ⟨w⟩ := hx
  obtain ⟨U, hUo, hxU, hUR, hUlt, -⟩ :=
    huni.toUniformChartAt.exists_isOpen_subset_regularPart hreg
  obtain ⟨W, hW, r, hr, hcl⟩ := huni.forall_subseq_clauses hI hIn hcompat
  refine ⟨hreg, U ∩ interior W, hUo.inter isOpen_interior,
    ⟨hxU, mem_interior_iff_mem_nhds.2 hW⟩, fun z hz => hUR hz.1, fun z hz => ?_,
    fun z hz => hUlt z hz.1⟩
  obtain ⟨x, hxz⟩ := hS.exists_pointConvergesWithin_extend z w.point
  obtain ⟨s, hs, hzs⟩ := hUlt z hz.1
  exact isSmoothAt_of_forall_subseq_eventually (fun hg => (hg.2 hs).not_gt hzs) x hxz hr
    (hcl z (interior_subset hz.2) x hxz)

/-! ## Consumer shapes, with the export's conclusion as a hypothesis -/

/-- **The domain clause below `sup I^∞`, given the export's conclusion** (Theorem 9.21 in atlas
form, the local form of `Lemma923DomainCorrected` used by `a1_open` and `thm921_atlas`; scout
S-DOM, route A′). `hexp` is the statement of Air's export `lemma923_chart_uniform_bounded`
(Lemma 9.23) with the proof abstracted: at every point of `R*` below a time of `I^∞`, `x_∞ ∈ R^∞`
and the bounded uniform chart clause hold. Label C given `hexp`. -/
theorem domain_below_of_export {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (hexp : ∀ x : (P none).flow.SpaceTime, IsSmoothAt C J hI hIn hcompat x →
      (∃ s ∈ I none, (x.time : ℝ) < s) →
        x ∈ (P none).flow.regularPart ∧ UniformBoundedChartAt P C J x)
    (xInf : (P none).flow.SpaceTime)
    (hx : IsSmoothAt C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    xInf ∈ (P none).flow.regularPart ∧
      ∃ U : Set (P none).flow.SpaceTime, IsOpen U ∧ xInf ∈ U ∧
        U ⊆ (P none).flow.regularPart ∧ U ⊆ smoothSet C J hI hIn hcompat ∧
        ∀ z ∈ U, ∃ s ∈ I none, (z.time : ℝ) < s :=
  let h := hexp xInf hx hlt
  UniformBoundedChartAt.exists_open_subset_smoothSet hS hI hIn hcompat xInf hx h.1 h.2

/-- **The hypothesis `huni` of the atlas form of Theorem 9.21, given the export's conclusion**
(scout S-DOM, route A′): at every point of `R*` below a time of `I^∞`, F0's uniform chart clause.
`hexp` is the statement of Air's export of Lemma 9.23 with the proof abstracted. Label C given
`hexp`. -/
theorem uniformChartAt_of_export
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (hexp : ∀ x : (P none).flow.SpaceTime, IsSmoothAt C J hI hIn hcompat x →
      (∃ s ∈ I none, (x.time : ℝ) < s) →
        x ∈ (P none).flow.regularPart ∧ UniformBoundedChartAt P C J x) :
    ∀ x ∈ smoothSet C J hI hIn hcompat, (∃ s ∈ I none, (x.time : ℝ) < s) →
      UniformChartAt P C J x :=
  fun x hx hlt => (hexp x hx hlt).2.toUniformChartAt

/-- **`R*` is open and `R* ⊆ R^∞`** (Theorem 9.21's domain clause in atlas form; R-L9A's A1,
`a1_open`; scout S-DOM, route A′) when every point of `R*` lies below a time of `I^∞` (the scope
of P-DOU's `a1_open_of_forall`; V-9), given the export's conclusion `hexp` (Lemma 9.23, Air).
Label C given `hexp` and `hlt`. -/
theorem a1_open_of_export {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (hexp : ∀ x : (P none).flow.SpaceTime, IsSmoothAt C J hI hIn hcompat x →
      (∃ s ∈ I none, (x.time : ℝ) < s) →
        x ∈ (P none).flow.regularPart ∧ UniformBoundedChartAt P C J x)
    (hlt : ∀ x ∈ smoothSet C J hI hIn hcompat, ∃ s ∈ I none, (x.time : ℝ) < s) :
    IsOpen (smoothSet C J hI hIn hcompat) ∧
      smoothSet C J hI hIn hcompat ⊆ (P none).flow.regularPart := by
  refine ⟨isOpen_iff_forall_mem_open.mpr fun x hx => ?_, fun x hx =>
    (domain_below_of_export hS hI hIn hcompat hexp x hx (hlt x hx)).1⟩
  obtain ⟨-, U, hUo, hxU, -, hUs, -⟩ :=
    domain_below_of_export hS hI hIn hcompat hexp x hx (hlt x hx)
  exact ⟨U, hUs, hUo, hxU⟩

end Bamler.MetricFlow.SmoothConvergence

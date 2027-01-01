/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartConjugate
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomainBounded
import RicciFlow.Bamler.MetricFlow.ConvergenceChartZeroDimConjugate
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformStage

/-!
# The export of Lemma 9.23 to Theorem 9.21 (lanes UC-G and L7-A)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4:
Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`, l.5465) in the form in
which the atlas form of Theorem 9.21 (`Thm_smooth_convergence`, l.5430) consumes it. At a point
`x_∞` at which the convergence is smooth (Definition 9.20) and which lies below a time of `I^∞`,
`x_∞` is a regular point of `X^∞`, and along a further subsequence of every subsequence there is
an atlas member of Theorem 9.21 (F0's `ConvergenceChart`) whose image contains one neighbourhood
`W` of `x_∞`, chosen before the subsequence, and whose stage charts have the bounds of
Definition 9.20 at one scale `ρ`, also chosen before the subsequence, over the chart points of
`W` (`UniformBoundedChartAt`).

This is the export of the route-A′ contract (the related development, lead-side definitions in
`ConvergenceChartDomainBounded`, IC-107): `lemma923_chart_uniform_bounded` is its statement, so
`domain_below_of_export hS hI hIn hcompat (lemma923_chart_uniform_bounded hS hI hIn hcompat)` gives
the domain clause of Theorem 9.21 below `sup I^∞` ("`R*` is open and `R* ⊆ R^∞`"). Scout S-L9's
`lemma923_chart` and `lemma923_chart_uniform` are corollaries.

## Route

Along each subsequence `σ`, UC-H (`Witness.exists_uniform_chartRealization_stageBounds`) gives a
chart realization `D` with `MassPos` and, for every kernel extension with the heat and conjugate
fields, the image and stage-bound clauses on `W = P^*(x_∞; ρ_W)` at the scale `ρ`. The member is
A0d's `KernelExtension.toConvergenceChart` along `ns = D.idx ∘ Φ.d`, with every input discharged:
a limit map `Φ` from `MassPos`, a kernel extension, `HeatField` (L6b), `ConjugateField` (S6 and
S7(a)), Theorem 9.21(c) (CP-c4) and Theorem 9.21(f) (L7F for `n ≠ 0`, S7 for `n = 0`). It lives
over the index map `(o.map ns).map σ` and is rebuilt over `o.map (σ ∘ ns)` by
`ConvergenceChart.ofMapMap`. `x_∞ ∈ R^∞` is CP-D's `isRegularPoint_xInf`.

## Main results

* `ConvergenceChart.ofMapMap`: an atlas member over `(o.map ns).map σ` is one over
  `o.map (σ ∘ ns)`, with the same data.
* `KernelExtension.conjugateTendsto_toRegularChart_all`: A0d's `hf` for chart realizations in
  every dimension (L7F and S7 by cases on `n`).
* `Realization.IsChartRealization.exists_convergenceChart_stageBoundsOn`: for a chart realization
  with `MassPos` and UC-H's clauses on `W`, `x_∞ ∈ R^∞` and an atlas member with the stage bounds
  on `W`.
* `lemma923_chart_uniform_bounded`: the export of the route-A′ contract.
* `lemma923_chart`, `lemma923_chart_uniform`: scout S-L9's local and uniform chart forms.

## Labels

`lemma923_chart_uniform_bounded`, `lemma923_chart` and `lemma923_chart_uniform` are **C given their
hypotheses** (`Setting`, `IsSmoothAt`, `t(x_∞) < sup I^∞`), on the statement-level grounds of
`φ_∞` (the corrected domain: the open window `(lo, hi)` and `M' = D.space`) and of the
subsequential atlas form (a further subsequence of every subsequence; (c) and (f) hereditary).
`MassPos` is discharged (UC4 through UC-H).
`Realization.IsChartRealization.exists_convergenceChart_stageBoundsOn` is **C given
`IsChartRealization`, `hb`, `hwk`, `MassPos` and UC-H's three clauses on `W` at scale `ρ`** (`hX`,
for every kernel extension with `HeatField` and `ConjugateField`), on the statement-level grounds
of `φ_∞` and the subsequential atlas form. `ConvergenceChart.ofMapMap` and its lemmas are **P**
(generic F0/A0a API). `KernelExtension.conjugateTendsto_toRegularChart_all` is **C given
`HeatField`, `ConjugateField`, `IsChartRealization`, `hb`, `hwk`**, on the statement-level grounds
of `φ_∞` and F0's subsequential, hereditary (f); the case split is P. No K.
-/

open Set Filter Topology
open DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-! ### Rebuilding an atlas member along `Option.map_map` -/

/-- **An atlas member over `(o.map ns).map σ` is one over `o.map (σ ∘ ns)`** (generic F0/A0a API,
label P), with the same limit chart, stage charts and stage maps: the two index maps agree on
`none` and on every `some k` by reduction, so the data and the fields of Theorem 9.21(a) are
reused, and the hereditary fields (c) and (f) are moved by A0a's `ConvergesIff.reindex_congr` and
`ConjugateTendsto.reindex_congr` along `Option.map_map`, as in `ConvergenceChart.comp`. It turns
A0d's member of a realization along `σ`, which lives over `(o.map (D.idx ∘ Φ.d)).map σ`, into the
form of F0's `UniformChartAt` and of `UniformBoundedChartAt`. -/
def ConvergenceChart.ofMapMap {σ ns : ℕ → ℕ}
    (K : ConvergenceChart (fun o => P ((o.map ns).map σ))
      ((C.reindex (Option.map σ)).reindex (Option.map ns)) J) :
    ConvergenceChart (fun o => P (o.map (σ ∘ ns))) (C.reindex (Option.map (σ ∘ ns))) J where
  lim := K.lim
  chart := K.chart
  toCarrier := K.toCarrier
  eventually_embedding := K.eventually_embedding
  metric_tendsto := K.metric_tendsto
  converges_iff κ hκ := ConvergesIff.reindex_congr
    (f := fun o => ((o.map κ).map ns).map σ) (g := fun o => (o.map κ).map (σ ∘ ns))
    (funext fun o => Option.map_map σ ns (o.map κ)) HEq.rfl HEq.rfl HEq.rfl
    (K.converges_iff κ hκ)
  conjugate_tendsto κ hκ := ConjugateTendsto.reindex_congr
    (f := fun o => ((o.map κ).map ns).map σ) (g := fun o => (o.map κ).map (σ ∘ ns))
    (funext fun o => Option.map_map σ ns (o.map κ)) HEq.rfl HEq.rfl HEq.rfl
    (K.conjugate_tendsto κ hκ)

/-- The limit chart of a rebuilt member is that of the member (label P). -/
@[simp] theorem ConvergenceChart.ofMapMap_lim {σ ns : ℕ → ℕ}
    (K : ConvergenceChart (fun o => P ((o.map ns).map σ))
      ((C.reindex (Option.map σ)).reindex (Option.map ns)) J) :
    K.ofMapMap.lim = K.lim :=
  rfl

/-- The stage charts of a rebuilt member are those of the member (label P). -/
@[simp] theorem ConvergenceChart.ofMapMap_chart {σ ns : ℕ → ℕ}
    (K : ConvergenceChart (fun o => P ((o.map ns).map σ))
      ((C.reindex (Option.map σ)).reindex (Option.map ns)) J) (k : ℕ) :
    K.ofMapMap.chart k = K.chart k :=
  rfl

/-- The stage maps of a rebuilt member are those of the member (label P). -/
@[simp] theorem ConvergenceChart.ofMapMap_toCarrier {σ ns : ℕ → ℕ}
    (K : ConvergenceChart (fun o => P ((o.map ns).map σ))
      ((C.reindex (Option.map σ)).reindex (Option.map ns)) J) (k : ℕ) :
    K.ofMapMap.toCarrier k = K.toCarrier k :=
  rfl

/-- **The stage bounds of the route-A′ contract pass to the rebuilt member** (label P): they read
only the limit chart, the stage charts and the stage maps, which are unchanged. -/
theorem ConvergenceChart.stageBoundsOn_ofMapMap {σ ns : ℕ → ℕ}
    (K : ConvergenceChart (fun o => P ((o.map ns).map σ))
      ((C.reindex (Option.map σ)).reindex (Option.map ns)) J)
    (W : Set (P none).flow.SpaceTime) (ρ : ℝ) :
    K.ofMapMap.StageBoundsOn W ρ ↔ K.StageBoundsOn W ρ :=
  Iff.rfl

/-! ### The atlas member of a chart realization, with stage bounds -/

namespace Lemma923Map

section Chart

variable {H : ℝ≥0} {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {rc : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier} {hrc : 0 < rc} {r₁ R₁ : ℝ}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hrc r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}

/-- **Theorem 9.21(f) chartwise for `φ_∞`, in every dimension: A0d's `hf` for chart
realizations** (F0's hereditary `ConjugateTendsto` for the chart `φ_∞ = X.toRegularChart` of the
proof of Lemma 9.23, along every `κ`, on V-9's corrected domain). By cases on `n`: L7F's
`conjugateTendsto_toRegularChart` for `n ≠ 0` and S7's `conjugateTendsto_toRegularChart_zero`
(with `D.IsSmooth` from the chart link) for `n = 0`. Label: C given `HeatField`,
`ConjugateField`, `IsChartRealization`, `hb`, `hwk`, on the statement-level grounds of `φ_∞` and
F0's subsequential, hereditary (f); the case split is P. -/
theorem KernelExtension.conjugateTendsto_toRegularChart_all {α : ℝ} {Φ : LimitMap D} {Cs : ℝ}
    (X : KernelExtension Φ Cs) (hheat : X.HeatField) (hconj : X.ConjugateField)
    (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes) :
    ∀ κ : ℕ → ℕ, StrictMono κ →
      ConjugateTendsto (fun o => P ((o.map κ).map (D.idx ∘ Φ.d)))
        ((C.reindex (Option.map (D.idx ∘ Φ.d))).reindex (Option.map κ))
        (X.toRegularChart hheat hconj) (fun k => D.chart (Φ.d (κ k)))
        (fun k => X.stageMap hheat hconj (κ k)) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · exact X.conjugateTendsto_toRegularChart_zero h0 hheat hconj h.isSmooth
  · have : NeZero n := ⟨hpos.ne'⟩
    exact KernelExtension.conjugateTendsto_toRegularChart (X := X) (hheat := hheat)
      (hconj := hconj) (h := h) (hb := hb) (hwk := hwk)

/-- **The atlas member of a chart realization, with stage bounds on `W`** (Lemma 9.23 and
Theorem 9.21, the per-subsequence step of the route-A′ export; label C given
`IsChartRealization`, `hb`, `hwk`, `MassPos` and UC-H's three clauses on `W` at scale `ρ` (`hX`,
for every kernel extension with `HeatField` and `ConjugateField`), on the statement-level grounds
of `φ_∞` and the subsequential atlas form). Let `D` be a chart
realization with the bounds `hb` of Definition 9.20, the chart windows `hwk` and `MassPos`, and
suppose that, for every kernel extension of every limit map with the heat and conjugate fields,
`W` lies in the image of `φ_∞`, that image lies below a time of `I^∞`, and the member triple has
the contract's stage bounds on `W` at scale `ρ` (UC-H's clauses). Then `x_∞ ∈ R^∞` (CP-D) and
there are a subsequence `ns` and an atlas member over it with the same three properties, the last
as `ConvergenceChart.StageBoundsOn`. The member is A0d's `toConvergenceChart` along
`ns = D.idx ∘ Φ.d` for a limit map `Φ` (`MassPos`) and a kernel extension `X`, with `HeatField`
(L6b), `ConjugateField` (S6 and S7(a)), (c) (CP-c4) and (f)
(`conjugateTendsto_toRegularChart_all`). -/
theorem Realization.IsChartRealization.exists_convergenceChart_stageBoundsOn
    (hC : D.IsChartRealization ψ hn yk) {α : ℝ}
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes)
    (hmp : D.MassPos) {W : Set (P none).flow.SpaceTime} {ρ : ℝ}
    (hX : ∀ (Φ : LimitMap D) (Cs : ℝ) (X : KernelExtension Φ Cs) (hheat : X.HeatField)
      (hconj : X.ConjugateField),
      W ⊆ range (X.toRegularChart hheat hconj).toSpaceTime ∧
      (∀ z ∈ range (X.toRegularChart hheat hconj).toSpaceTime,
        ∃ s ∈ I none, (z.time : ℝ) < s) ∧
      ∀ (p : (X.toRegularChart hheat hconj).Carrier)
        (t : (X.toRegularChart hheat hconj).times),
        (X.toRegularChart hheat hconj).toSpaceTime (p, t) ∈ W →
          ∃ α' : ℝ, 0 < α' ∧ ∀ᶠ y in 𝓝 (p, (t : ℝ)) ×ˢ (atTop : Filter ℕ),
            ((D.chart (Φ.d y.2)).toChartFlow (D.toCarrier (Φ.d y.2) y.1.1.down.1)
                y.1.2).Bounds ρ α' ∧
              Icc (y.1.2 - ρ ^ 2) (y.1.2 + ρ ^ 2) ⊆ (D.chart (Φ.d y.2)).openTimes) :
    xInf ∈ (P none).flow.regularPart ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ K : ConvergenceChart (fun o => P (o.map ns)) (C.reindex (Option.map ns)) J,
        W ⊆ range K.lim.toSpaceTime ∧
          (∀ z ∈ range K.lim.toSpaceTime, ∃ s ∈ I none, (z.time : ℝ) < s) ∧
            K.StageBoundsOn W ρ := by
  obtain ⟨Φ⟩ := D.exists_limitMap hmp
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  have hheat : X.HeatField := X.heatField_of_isChartRealization hC hb hwk
  have hconj : X.ConjugateField := X.conjugateField_of_isChartRealization_all hC hb hwk
  obtain ⟨hsub, hbelow, hstage⟩ := hX Φ Cs X hheat hconj
  let K := X.toConvergenceChart hheat hconj hC.isSmooth
    (X.convergesIff_toRegularChart_comp hheat hconj)
    (X.conjugateTendsto_toRegularChart_all hheat hconj hC hb hwk)
  exact ⟨X.isRegularPoint_xInf hheat hconj, D.idx ∘ Φ.d, D.strictMono_idx.comp Φ.strictMono_d,
    K, hsub, hbelow, (ConvergenceChart.stageBoundsOn_iff_data K W ρ).2 hstage⟩

end Chart

end Lemma923Map

/-! ### The export -/

open Lemma923Map

/-- **Lemma 9.23, exported to Theorem 9.21 (route A′)** (Bamler 2023, Lemma 9.23 and the domain
clause of Theorem 9.21; the statement of the route-A′ contract, the related development). In the
setting of Section 9.4, if the convergence is smooth at `x_∞` (Definition 9.20) and `x_∞` lies
below a time of `I^∞`, then `x_∞ ∈ R^∞` and the bounded uniform chart clause holds: one
neighbourhood `W` of `x_∞` and one scale `ρ > 0`, both chosen before the subsequence, such that
along a further subsequence `ns` of every subsequence `σ` some atlas member of Theorem 9.21 has
`W` in its image, its image below a time of `I^∞`, and the stage bounds of Definition 9.20 at
scale `ρ` over the chart points of `W`. Here `W = P^*(x_∞; ρ_W)`. Label C given `Setting`,
`IsSmoothAt` and `t(x_∞) < sup I^∞`, on the statement-level grounds of `φ_∞` (corrected domain)
and of the subsequential atlas form; `MassPos` is discharged. -/
theorem lemma923_chart_uniform_bounded {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (xInf : (P none).flow.SpaceTime)
    (hx : IsSmoothAt C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    xInf ∈ (P none).flow.regularPart ∧ UniformBoundedChartAt P C J xInf := by
  obtain ⟨w⟩ := hx
  obtain ⟨r, hr, α, δu, ρu, A', ρ, ρW₀, -, -, -, -, hρ, hρW₀, htimes, h⟩ :=
    w.exists_uniform_chartRealization_stageBounds hS hlt
  have hρW : (0 : ℝ≥0) < ⟨ρW₀, hρW₀.le⟩ := hρW₀
  have hbW := htimes ⟨ρW₀, hρW₀.le⟩ hρW le_rfl
  have key : ∀ σ : ℕ → ℕ, StrictMono σ →
      xInf ∈ (P none).flow.regularPart ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∃ K : ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
            (C.reindex (Option.map (σ ∘ ns))) J,
          (P none).flow.parabolicBall xInf ⟨ρW₀, hρW₀.le⟩ hbW ⊆ range K.lim.toSpaceTime ∧
            (∀ z ∈ range K.lim.toSpaceTime, ∃ s ∈ I none, (z.time : ℝ) < s) ∧
              K.StageBoundsOn ((P none).flow.parabolicBall xInf ⟨ρW₀, hρW₀.le⟩ hbW) ρ := by
    intro σ hσ
    obtain ⟨n, -, φ₀, -, ψ, hn, yk, hb, hwk, -, L, D, hC, hmp, -, hX⟩ := h σ hσ
    obtain ⟨hR, ns, hns, K, hWK, hbelow, hst⟩ :=
      Realization.IsChartRealization.exists_convergenceChart_stageBoundsOn
        (P := fun o => P (o.map σ)) (C := C.reindex (Option.map σ))
        (xs := fun k => w.point (σ k)) (φ₀ := φ₀) (ψ := ψ) (L := L) (D := D) hC hb hwk hmp
        fun Φ Cs X hheat hconj =>
          let hX' := hX Φ Cs X hheat hconj
          let hball := hX'.2 ⟨ρW₀, hρW₀.le⟩ hρW le_rfl hbW
          ⟨hball.1, hX'.1, hball.2⟩
    exact ⟨hR, ns, hns, K.ofMapMap, hWK, hbelow, (K.stageBoundsOn_ofMapMap _ ρ).2 hst⟩
  exact ⟨(key id strictMono_id).1, (P none).flow.parabolicBall xInf ⟨ρW₀, hρW₀.le⟩ hbW,
    (P none).flow.parabolicBall_mem_nhds xInf _ hρW hbW, ρ, hρ, fun σ hσ => (key σ hσ).2⟩

/-- **Lemma 9.23, local chart form** (scout S-L9's L7 export; Bamler 2023, Lemma 9.23 for the
atlas form of Theorem 9.21): below `sup I^∞`, a point at which the convergence is smooth is the
image of an atlas member along some subsequence, whose image lies below a time of `I^∞`. The
corollary of `lemma923_chart_uniform_bounded` along the identity subsequence. Label C given
`Setting`, `IsSmoothAt` and `t(x_∞) < sup I^∞`, on the same grounds. -/
theorem lemma923_chart {H : ℝ≥0} (hS : Setting P C J H) (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (hx : IsSmoothAt C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ K : ConvergenceChart (fun o => P (o.map ns)) (C.reindex (Option.map ns)) J,
        xInf ∈ range K.lim.toSpaceTime ∧
          ∀ z ∈ range K.lim.toSpaceTime, ∃ s ∈ I none, (z.time : ℝ) < s := by
  obtain ⟨-, W, hW, ρ, -, hmem⟩ := lemma923_chart_uniform_bounded hS hI hIn hcompat xInf hx hlt
  obtain ⟨ns, hns, K, hWK, hbelow, -⟩ := hmem id strictMono_id
  exact ⟨ns, hns, K, hWK (mem_of_mem_nhds hW), hbelow⟩

/-- **Lemma 9.23, uniform chart form** (scout S-L9's `lemma923_chart_uniform`, F0's
`UniformChartAt`; Bamler 2023, Lemma 9.23 for the atlas form of Theorem 9.21): one neighbourhood
of `x_∞`, independent of the subsequence, lies in the image of an atlas member along a further
subsequence of every subsequence. `lemma923_chart_uniform_bounded` through IC-107's
`UniformBoundedChartAt.toUniformChartAt`. Label C given `Setting`, `IsSmoothAt` and
`t(x_∞) < sup I^∞`, on the same grounds. -/
theorem lemma923_chart_uniform {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (xInf : (P none).flow.SpaceTime)
    (hx : IsSmoothAt C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    UniformChartAt P C J xInf :=
  (lemma923_chart_uniform_bounded hS hI hIn hcompat xInf hx hlt).2.toUniformChartAt

end Bamler.MetricFlow.SmoothConvergence

end

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartConvergesForward
import RicciFlow.Bamler.MetricFlow.Lemma923ChartConvergesBackward
import RicciFlow.Bamler.MetricFlow.Lemma923ChartAssembly
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-!
# Theorem 9.21(c) for the chart `φ_∞` of Lemma 9.23, in the atlas form

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Theorem 9.21(c) for the chart `φ_∞` of Lemma 9.23 (the paragraph after Claim 9.23.8, TeX
l.5975–6011). Lane L7-c, checkpoint CP-c4.

The two directions (`KernelExtension.exists_tendsto_of_pointConvergesWithin`,
`KernelExtension.pointConvergesWithin_of_tendsto`) are stated for `X.toSpaceTime` on `M' = D.space`
along `idx ∘ d ∘ κ`. Here they are read in the frozen field `ConvergesIff`
(`RicciFlow.Bamler.MetricFlow.ConvergenceChart`, F0) of the regular chart
`φ_∞ = X.toRegularChart hheat hconj`, whose carrier is `ULift.{u} M'`; the spatial maps of the stage
charts are `q ↦ D.toCarrier (d (κ k)) q.down.1`.

## Main results

- `KernelExtension.convergesIff_toRegularChart`: Theorem 9.21(c) (`ConvergesIff`) for `φ_∞` and the
  stage charts `D.chart ∘ d ∘ κ` along the reindexed data `fun o => P (o.map (idx ∘ d ∘ κ))`, for
  every strictly increasing `κ`.
- `KernelExtension.convergesIff_toRegularChart_comp`: the same with the index map written as the
  composite `(o.map κ).map (idx ∘ d)`, the hereditary field `converges_iff` of a
  `ConvergenceChart` of the data reindexed along `ns = idx ∘ d` (the hypothesis `hc` of scout
  S-L9's A0 adapter), by the A0a transport `ConvergesIff.reindex_congr`.

## Labels

`convergesIff_toRegularChart` and `convergesIff_toRegularChart_comp` are **C given `HeatField` and
`ConjugateField`** (the hypotheses `hheat`, `hconj` that make `φ_∞` a regular chart; Claim
9.23.8), on the statement-level grounds of the two direction theorems: the corrected domain (the
realization's open window `(lo, hi)` for `I'`, `M' = D.space`) and the subsequential atlas form
along `ns ∘ κ`; and **C on `MassPos` through `Φ`** (`Φ` exists given `MassPos`, discharged for every
`Witness` chart realization since IC-90), a dependence, not a ground. The proof repairs at TeX
l.5981 and l.5992 (in `Lemma923ChartConvergesForward`) are not grounds. The transport through
`ULift` is **P**. There is no new K. (Wording per R-AIR14 F1.)
-/

open Set Filter Topology
open DifferentialGeometry RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : NNReal}
  {n : ℕ} {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

namespace KernelExtension

/-- **Theorem 9.21(c) for `φ_∞`** (L7-c, CP-c4): for every strictly increasing `κ`, a sequence of
points of the stage flows converges within `𝔉` to `φ_∞(p, w)` along `idx ∘ d ∘ κ` if and only if,
for large `k`, it is the stage chart `D.chart (d (κ k))` at chart coordinates converging to
`(p, w)`. The regular chart is `φ_∞ = X.toRegularChart hheat hconj` (carrier `ULift.{u} M'`); the
two directions are `exists_tendsto_of_pointConvergesWithin` and `pointConvergesWithin_of_tendsto`,
read through the homeomorphism `ULift.{u} M' ≃ M'`. -/
theorem convergesIff_toRegularChart (X : KernelExtension Φ Cs) (hheat : X.HeatField)
    (hconj : X.ConjugateField) {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    ConvergesIff (fun o => P (o.map (D.idx ∘ Φ.d ∘ κ))) (C.reindex (Option.map (D.idx ∘ Φ.d ∘ κ)))
      J (X.toRegularChart hheat hconj) (fun k => D.chart (Φ.d (κ k)))
      (fun k q => D.toCarrier (Φ.d (κ k)) q.down.1) := by
  let e : ULift.{u} D.spaceOpens → D.space := fun a => ⟨a.down.1, a.down.2⟩
  let e' : D.space → ULift.{u} D.spaceOpens := fun a => ULift.up ⟨a.1, a.2⟩
  have he : Continuous e := (continuous_subtype_val.comp continuous_uliftDown).subtype_mk _
  have he' : Continuous e' := continuous_uliftUp.comp (continuous_subtype_val.subtype_mk _)
  intro p w xs
  constructor
  · intro hx
    obtain ⟨q, hq, hlim⟩ := X.exists_tendsto_of_pointConvergesWithin hκ (e p) w xs hx
    refine ⟨fun k => (e' (q k).1, (q k).2), hq, ?_⟩
    exact (((he'.comp continuous_fst).prodMk continuous_snd).tendsto (e p, (w : ℝ))).comp hlim
  · rintro ⟨q, hq, hlim⟩
    exact X.pointConvergesWithin_of_tendsto hκ (e p) w xs (fun k => (e (q k).1, (q k).2)) hq
      ((((he.comp continuous_fst).prodMk continuous_snd).tendsto (p, (w : ℝ))).comp hlim)

/-- **The hereditary field (c) of the atlas member built from `φ_∞`** (scout S-L9's hypothesis
`hc` of the A0 adapter): `convergesIff_toRegularChart` with the index map of the data reindexed
along `ns = idx ∘ d` and then along `κ`, written as the composite `(o.map κ).map (idx ∘ d)`. The
two index maps agree as functions (`Option.map_map`) but are not definitionally equal for a
variable `o` (the two `ConvergesIff` statements are nevertheless `isDefEq` at default transparency,
R-AIR14 A5); the field is moved by the A0a transport `ConvergesIff.reindex_congr`. -/
theorem convergesIff_toRegularChart_comp (X : KernelExtension Φ Cs) (hheat : X.HeatField)
    (hconj : X.ConjugateField) :
    ∀ κ : ℕ → ℕ, StrictMono κ →
      ConvergesIff (fun o => P ((o.map κ).map (D.idx ∘ Φ.d)))
        ((C.reindex (Option.map (D.idx ∘ Φ.d))).reindex (Option.map κ)) J
        (X.toRegularChart hheat hconj) (fun k => D.chart (Φ.d (κ k)))
        (fun k q => D.toCarrier (Φ.d (κ k)) q.down.1) := fun κ hκ =>
  ConvergesIff.reindex_congr (f := Option.map (D.idx ∘ Φ.d ∘ κ))
    (g := fun o => (o.map κ).map (D.idx ∘ Φ.d))
    (funext fun o => (Option.map_map (D.idx ∘ Φ.d) κ o).symm) HEq.rfl HEq.rfl HEq.rfl
    (X.convergesIff_toRegularChart hheat hconj hκ)

end KernelExtension

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end

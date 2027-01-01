/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChart
import RicciFlow.Bamler.MetricFlow.LocalLimitW1Convergence
import RicciFlow.Bamler.MetricFlow.ConjugateFlowTimewise
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactnessTools
import RicciFlow.Bamler.MetricFlow.Lemma923ChartCarrier
import RicciFlow.Bamler.Spacetime.FlowBoxBasic
import DifferentialGeometry.Topology.Manifold.ULift

/-!
# Atlas members along subsequences (lane item A0a)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Theorem 9.21 in the owner's atlas form (`ConvergenceChart`, frozen in `ConvergenceChart`). This
file is the subsequence API that the atlas theorem (lane L9, items A2–A5) needs: restriction of
an atlas member to a further subsequence, finite modification of its index map, and the passage
of journal Definition 9.20 to subsequences. It proves no claim of the paper; all results are
infrastructure (label P).

## Main results

- `ConvergenceChart.comp`: **restriction of an atlas member to a further subsequence `κ`**, with
  the same limit chart and the stage data `chart ∘ κ`, `toCarrier ∘ κ` (definitional); the
  hereditary fields (c), (f) are transported along `Option.map κ ∘ Option.map κ' =
  Option.map (κ ∘ κ')` (`ConvergesIff.reindex_congr`, `ConjugateTendsto.reindex_congr`); along
  `κ = id` they give (c), (f) of the sequence itself (`ConvergenceChart.convergesIff_self`,
  `ConvergenceChart.conjugateTendsto_self`).
- `exists_regularChart_empty_times`: a junk regular chart of any metric flow, with point carrier
  `ULift ℝ⁰` and empty times.
- `ConvergenceChart.exists_of_eventuallyEq`: **finite modification of the index map**: an atlas
  member along `σ` gives one along any `σ'` eventually equal to `σ`, with the same limit chart.
  The hereditary (c), (f) survive: along every `κ`, the tail `κ ∘ (· + N)` sees equal index maps,
  and (c), (f) pass from the tail to the whole sequence (`ConvergesIff.of_tail`,
  `ConjugateTendsto.of_tail`, from the finite-modification invariance of convergence within a
  correspondence, `pointConvergesWithin_of_tail`, `conjugateFlowConvergesWithin_of_tail`).
- `eventually_of_forall_subseq`: a property holding eventually along a further subsequence of
  every subsequence holds eventually (S-L9's B7 core, lifted from the probe).
- `isSmoothAt_comp_strictMono`: **journal Definition 9.20 passes to subsequences**, with the same
  witness scale; the terminal `noVanishing` clause by padding a vanishing family with the witness
  points themselves (`padSubseq`, `TerminalClause.comp_strictMono`).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

/-! ## Finite modification of convergence within a correspondence -/

section Tail

variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

/-- **Convergence of conjugate heat flows within a correspondence passes from the tail
`n ↦ n + N` to the whole sequence** (journal Definition 6.7; `of_reindex_add` with `κ = id`). -/
theorem conjugateFlowConvergesWithin_of_tail {C : MetricFlow.Correspondence.{u, v} F A}
    {B : Set ℝ} (hB : B ⊆ A) {S : Option ℕ → Set ℝ} {hS : ∀ o, S o ⊆ I o}
    {μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow} {J : Set ℝ} (N : ℕ)
    (h : ((C.reindex (Option.map (· + N))).restrictTime hB).ConjugateFlowConvergesWithin
      (fun o => S (o.map (· + N))) (fun o => hS (o.map (· + N))) (fun o => μ (o.map (· + N))) J) :
    (C.restrictTime hB).ConjugateFlowConvergesWithin S hS μ J := by
  have key : ∀ f : Option ℕ → Option ℕ, f = id →
      ((C.reindex f).restrictTime hB).ConjugateFlowConvergesWithin (fun o => S (f o))
        (fun o => hS (f o)) (fun o => μ (f o)) J →
      (C.restrictTime hB).ConjugateFlowConvergesWithin S hS μ J := by
    rintro f rfl h
    exact h
  exact key _ Option.map_id
    (MetricFlow.Correspondence.ConjugateFlowConvergesWithin.of_reindex_add C hB hS μ (κ := id) N h)

/-- **Convergence of points within a correspondence passes from the tail `n ↦ n + N` to the
whole sequence** (journal Definition 6.10). With `PointConvergesWithin.comp_strictMono` it is
invariant under finite modification of the sequence. -/
theorem pointConvergesWithin_of_tail {C : MetricFlow.Correspondence.{u, v} F A}
    {T : ∀ o, I o} {x : ∀ o, (F o).Slice (T o)} {J₀ : Set ℝ} (N : ℕ)
    (h : (C.reindex (Option.map (· + N))).PointConvergesWithin (fun o => T (o.map (· + N)))
      (fun o => x (o.map (· + N))) J₀) :
    C.PointConvergesWithin T x J₀ := by
  obtain ⟨hT, hμ⟩ := (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ J₀).mp h
  exact (MetricFlow.Correspondence.pointConvergesWithin_iff C T x J₀).mpr
    ⟨(tendsto_add_atTop_iff_nat N).mp hT, fun a b hab =>
      conjugateFlowConvergesWithin_of_tail _ N (hμ a b hab)⟩

/-- Convergence of points within a correspondence depends on the family of space-time points
only (a congruence for rewriting the family). -/
theorem pointConvergesWithin_congr {C : MetricFlow.Correspondence.{u, v} F A}
    {X Y : ∀ o, (F o).SpaceTime} (h : X = Y) (J₀ : Set ℝ) :
    C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J₀ ↔
      C.PointConvergesWithin (fun o => (Y o).time) (fun o => (Y o).point) J₀ := by
  subst h
  rfl

end Tail

/-- **`C^∞_loc` convergence passes from the tail `k ↦ k + N` to the whole sequence.** -/
theorem CInfLocConvergesOn.of_tail {n : ℕ} {M : Type w} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {S : Set (ℝ × M)} {f : ℕ → ℝ × M → ℝ}
    {fInf : ℝ × M → ℝ} (N : ℕ) (h : CInfLocConvergesOn (n := n) S (fun k => f (k + N)) fInf) :
    CInfLocConvergesOn (n := n) S f fInf := by
  refine ⟨fun U hU x hx => ?_, fun c hc K hK hKU p ε hε => ?_⟩
  · obtain ⟨t, ht, hev⟩ := h.1 U hU x hx
    exact ⟨t, ht, Filter.eventually_of_eventually_add (Q := fun m => ∀ y ∈ t, (fInf y, f m y) ∈ U)
      N hev⟩
  · obtain ⟨k₀, hk₀⟩ := h.2 c hc K hK hKU p ε hε
    refine ⟨k₀ + N, fun k hk r hr z hz => ?_⟩
    have := hk₀ (k - N) (by omega) r hr z hz
    simp only [Nat.sub_add_cancel (show N ≤ k by omega)] at this
    exact this

/-! ## The hereditary fields along subsequences -/

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **`extend` commutes with reindexing**: reindexing the family `(x_∞, x_n)` along
`Option.map κ` is the family `(x_∞, x_{κ n})` of the reindexed flows. -/
theorem extend_comp (κ : ℕ → ℕ) (xInf : (P none).flow.SpaceTime)
    (xs : ∀ n, (P (some n)).flow.SpaceTime) :
    (fun o : Option ℕ => extend xInf xs (o.map κ)) =
      extend (P := fun o => P (o.map κ)) xInf (fun n => xs (κ n)) := by
  funext o
  cases o <;> rfl

/-- **Transport of the chartwise (c) along equal index maps**: `ConvergesIff` for the family
`fun o => P (f o)` and the correspondence `C.reindex f` depends on the index map `f` only through
its values, for heterogeneously equal chart data. -/
theorem ConvergesIff.reindex_congr {f g : Option ℕ → Option ℕ} (hfg : f = g)
    {lim₁ : (P (f none)).flow.RegularChart} {lim₂ : (P (g none)).flow.RegularChart}
    {chart₁ : ∀ n : ℕ, (P (f (some n))).flow.RegularChart}
    {chart₂ : ∀ n : ℕ, (P (g (some n))).flow.RegularChart}
    {toCarrier₁ : ∀ n : ℕ, lim₁.Carrier → (chart₁ n).Carrier}
    {toCarrier₂ : ∀ n : ℕ, lim₂.Carrier → (chart₂ n).Carrier}
    (hlim : HEq lim₁ lim₂) (hchart : HEq chart₁ chart₂) (hto : HEq toCarrier₁ toCarrier₂)
    (h : ConvergesIff (fun o => P (f o)) (C.reindex f) J lim₁ chart₁ toCarrier₁) :
    ConvergesIff (fun o => P (g o)) (C.reindex g) J lim₂ chart₂ toCarrier₂ := by
  subst hfg
  obtain rfl := eq_of_heq hlim
  obtain rfl := eq_of_heq hchart
  obtain rfl := eq_of_heq hto
  exact h

/-- **Transport of the chartwise (f) along equal index maps** (as `ConvergesIff.reindex_congr`). -/
theorem ConjugateTendsto.reindex_congr {f g : Option ℕ → Option ℕ} (hfg : f = g)
    {lim₁ : (P (f none)).flow.RegularChart} {lim₂ : (P (g none)).flow.RegularChart}
    {chart₁ : ∀ n : ℕ, (P (f (some n))).flow.RegularChart}
    {chart₂ : ∀ n : ℕ, (P (g (some n))).flow.RegularChart}
    {toCarrier₁ : ∀ n : ℕ, lim₁.Carrier → (chart₁ n).Carrier}
    {toCarrier₂ : ∀ n : ℕ, lim₂.Carrier → (chart₂ n).Carrier}
    (hlim : HEq lim₁ lim₂) (hchart : HEq chart₁ chart₂) (hto : HEq toCarrier₁ toCarrier₂)
    (h : ConjugateTendsto (fun o => P (f o)) (C.reindex f) lim₁ chart₁ toCarrier₁) :
    ConjugateTendsto (fun o => P (g o)) (C.reindex g) lim₂ chart₂ toCarrier₂ := by
  subst hfg
  obtain rfl := eq_of_heq hlim
  obtain rfl := eq_of_heq hchart
  obtain rfl := eq_of_heq hto
  exact h

/-- **The chartwise (c) passes from the tail `n ↦ n + N` to the whole sequence**: within
convergence of points is invariant under finite modification (`pointConvergesWithin_of_tail`,
`PointConvergesWithin.comp_strictMono`), and so is eventual chart representation with converging
chart coordinates. -/
theorem ConvergesIff.of_tail {lim : (P none).flow.RegularChart}
    {chart : ∀ n : ℕ, (P (some n)).flow.RegularChart}
    {toCarrier : ∀ n : ℕ, lim.Carrier → (chart n).Carrier} (N : ℕ)
    (h : ConvergesIff (fun o => P (o.map (· + N))) (C.reindex (Option.map (· + N))) J lim
      (fun n => chart (n + N)) (fun n => toCarrier (n + N))) :
    ConvergesIff P C J lim chart toCarrier := by
  intro p t xs
  have hN : StrictMono (· + N : ℕ → ℕ) := fun _ _ hab => Nat.add_lt_add_right hab N
  have key := (pointConvergesWithin_congr (extend_comp (· + N) (lim.toSpaceTime (p, t)) xs) J).trans
    (h p t fun n => xs (n + N))
  constructor
  · intro hx
    obtain ⟨q, hq, hqt⟩ := key.mp (hx.comp_strictMono hN)
    refine ⟨fun n => q (n - N), Filter.eventually_of_eventually_add N ?_,
      hqt.comp (tendsto_sub_atTop_nat N)⟩
    filter_upwards [hq] with n hn
    rw [Nat.add_sub_cancel]
    exact hn
  · rintro ⟨q, hq, hqt⟩
    exact pointConvergesWithin_of_tail N (key.mpr ⟨fun n => q (n + N),
      (tendsto_add_atTop_nat N).eventually hq, (tendsto_add_atTop_iff_nat N).mpr hqt⟩)

/-- **The chartwise (f) passes from the tail `n ↦ n + N` to the whole sequence**: the data of the
whole sequence restrict to the tail (`ConjugateFlowConvergesWithin.comp_strictMono`), and
`C^∞_loc` convergence along the tail is convergence (`CInfLocConvergesOn.of_tail`). -/
theorem ConjugateTendsto.of_tail {lim : (P none).flow.RegularChart}
    {chart : ∀ n : ℕ, (P (some n)).flow.RegularChart}
    {toCarrier : ∀ n : ℕ, lim.Carrier → (chart n).Carrier} (N : ℕ)
    (h : ConjugateTendsto (fun o => P (o.map (· + N))) (C.reindex (Option.map (· + N))) lim
      (fun n => chart (n + N)) (fun n => toCarrier (n + N))) :
    ConjugateTendsto P C lim chart toCarrier := by
  intro T hT μ v J₀ hμ hv
  have hN : StrictMono (· + N : ℕ → ℕ) := fun _ _ hab => Nat.add_lt_add_right hab N
  exact CInfLocConvergesOn.of_tail N (h (fun o => T (o.map (· + N)))
    ((tendsto_add_atTop_iff_nat N).mpr hT) (fun o => μ (o.map (· + N)))
    (fun o => v (o.map (· + N))) J₀ (fun a b hab => (hμ a b hab).comp_strictMono hN)
    (fun o => hv (o.map (· + N))))

/-! ## Restriction to a further subsequence -/

/-- **Restriction of an atlas member to a further subsequence `κ`** (S-L9 probe l.184): the same
limit chart, the stage charts and maps along `κ` (data definitional). The hereditary (c), (f)
along `κ'` are those of `K` along `κ ∘ κ'`, transported along
`Option.map κ ∘ Option.map κ' = Option.map (κ ∘ κ')`. -/
def ConvergenceChart.comp (K : ConvergenceChart P C J) {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    ConvergenceChart (fun o => P (o.map κ)) (C.reindex (Option.map κ)) J where
  lim := K.lim
  chart k := K.chart (κ k)
  toCarrier k := K.toCarrier (κ k)
  eventually_embedding := hκ.tendsto_atTop.eventually K.eventually_embedding
  metric_tendsto := fun L hL a b hab m ε hε =>
    hκ.tendsto_atTop.eventually (K.metric_tendsto L hL a b hab m ε hε)
  converges_iff κ' hκ' := ConvergesIff.reindex_congr (Option.map_comp_map κ' κ).symm HEq.rfl
    HEq.rfl HEq.rfl (K.converges_iff (κ ∘ κ') (hκ.comp hκ'))
  conjugate_tendsto κ' hκ' := ConjugateTendsto.reindex_congr (Option.map_comp_map κ' κ).symm
    HEq.rfl HEq.rfl HEq.rfl (K.conjugate_tendsto (κ ∘ κ') (hκ.comp hκ'))

/-- The limit chart of a restriction is that of the member. -/
@[simp] theorem ConvergenceChart.comp_lim (K : ConvergenceChart P C J) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) : (K.comp hκ).lim = K.lim :=
  rfl

/-- The stage charts of a restriction are those of the member along `κ`. -/
@[simp] theorem ConvergenceChart.comp_chart (K : ConvergenceChart P C J) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) (k : ℕ) : (K.comp hκ).chart k = K.chart (κ k) :=
  rfl

/-- The stage maps of a restriction are those of the member along `κ`. -/
@[simp] theorem ConvergenceChart.comp_toCarrier (K : ConvergenceChart P C J) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) (k : ℕ) : (K.comp hκ).toCarrier k = K.toCarrier (κ k) :=
  rfl

/-- **The chartwise (c) of the sequence itself**: the hereditary field along `κ = id`,
transported along `Option.map id = id` (`C.reindex id` is `C` by `rfl`). -/
theorem ConvergenceChart.convergesIff_self (K : ConvergenceChart P C J) :
    ConvergesIff P C J K.lim K.chart K.toCarrier :=
  ConvergesIff.reindex_congr (f := Option.map id) (g := id) Option.map_id HEq.rfl
    HEq.rfl HEq.rfl (K.converges_iff id strictMono_id)

/-- **The chartwise (f) of the sequence itself**: the hereditary field along `κ = id`. -/
theorem ConvergenceChart.conjugateTendsto_self (K : ConvergenceChart P C J) :
    ConjugateTendsto P C K.lim K.chart K.toCarrier :=
  ConjugateTendsto.reindex_congr (f := Option.map id) (g := id) Option.map_id HEq.rfl
    HEq.rfl HEq.rfl (K.conjugate_tendsto id strictMono_id)

/-! ## A junk regular chart and finite modification of the index map -/

open DifferentialGeometry.Topology in
attribute [local instance] uliftChartedSpace isManifold_ulift in
/-- **A junk regular chart** (S-L9 probe l.205), for the finitely many stage indices of a finite
modification: chart manifold the point `ULift ℝ⁰`, empty times, every chart condition vacuous. -/
theorem exists_regularChart_empty_times {I' : Set ℝ} (F : MetricFlow.{u} I') :
    ∃ φ : F.RegularChart, φ.times = ∅ ∧ Nonempty φ.Carrier :=
  ⟨{ dim := 0
     Carrier := ULift.{u} (EuclideanSpace ℝ (Fin 0))
     times := ∅
     ordConnected_times := ordConnected_empty
     times_subset := empty_subset _
     metric _ := uliftMetric euclideanMetric
     isRicciFlowOn := ⟨fun c hc => (notMem_empty c hc).elim, fun t ht => (notMem_empty t ht).elim⟩
     slice t := (notMem_empty _ t.2).elim
     isOpenEmbedding := Topology.IsOpenEmbedding.of_isEmpty _
     localIsometry t := (notMem_empty _ t.2).elim
     heat _ hJ _ _ _ _ _ _ c hc := (notMem_empty c (hJ hc)).elim
     conjugate _ hJ _ _ _ := ⟨fun _ _ => 0, fun t ht => (notMem_empty t (hJ ht)).elim,
       fun t ht => (notMem_empty t (hJ ht)).elim, fun c hc => (notMem_empty c (hJ hc)).elim⟩ },
    rfl, ⟨⟨0⟩⟩⟩

/-- Cast of a stage chart with a spatial map into it along an equality of stage indices. -/
def stageCast {L : Type u} {m m' : ℕ} (e : m = m')
    (b : Σ φ : (P (some m)).flow.RegularChart, L → φ.Carrier) :
    Σ φ : (P (some m')).flow.RegularChart, L → φ.Carrier :=
  e ▸ b

/-- Properties of a stage chart with a spatial map are invariant under `stageCast`. -/
theorem stageCast_iff {L : Type u} {m m' : ℕ} (e : m = m')
    (Q : ∀ m, (Σ φ : (P (some m)).flow.RegularChart, L → φ.Carrier) → Prop)
    (b : Σ φ : (P (some m)).flow.RegularChart, L → φ.Carrier) :
    Q m' (stageCast e b) ↔ Q m b := by
  subst e
  rfl

/-- The junk stage data at stage `m`: the junk chart with a constant spatial map. -/
def junkStage (L : Type u) (m : ℕ) : Σ φ : (P (some m)).flow.RegularChart, L → φ.Carrier :=
  ⟨(exists_regularChart_empty_times (P (some m)).flow).choose,
    fun _ => (exists_regularChart_empty_times (P (some m)).flow).choose_spec.2.some⟩

/-- The stage data of an atlas member along `σ`, moved to `σ'` from stage `N` on (where
`σ = σ'`), and junk below `N`. -/
def ConvergenceChart.modStage {σ σ' : ℕ → ℕ}
    (K : ConvergenceChart (fun o => P (o.map σ)) (C.reindex (Option.map σ)) J) {N : ℕ}
    (hN : ∀ k, N ≤ k → σ k = σ' k) (k : ℕ) :
    Σ φ : (P (some (σ' k))).flow.RegularChart, K.lim.Carrier → φ.Carrier :=
  if hk : N ≤ k then stageCast (hN k hk) ⟨K.chart k, K.toCarrier k⟩ else junkStage _ _

/-- From stage `N` on, properties of the moved stage data are those of the member's. -/
theorem ConvergenceChart.modStage_iff {σ σ' : ℕ → ℕ}
    (K : ConvergenceChart (fun o => P (o.map σ)) (C.reindex (Option.map σ)) J) {N : ℕ}
    (hN : ∀ k, N ≤ k → σ k = σ' k) {k : ℕ} (hk : N ≤ k)
    (Q : ∀ m, (Σ φ : (P (some m)).flow.RegularChart, K.lim.Carrier → φ.Carrier) → Prop) :
    Q (σ' k) (K.modStage hN k) ↔ Q (σ k) ⟨K.chart k, K.toCarrier k⟩ := by
  rw [ConvergenceChart.modStage, dite_eq_left hk]
  exact stageCast_iff _ Q _

/-- **The finite modification of an atlas member**: along `σ'`, with the limit chart of `K`, the
moved stage data from stage `N` on and junk data below. -/
def ConvergenceChart.ofEventuallyEq {σ σ' : ℕ → ℕ}
    (K : ConvergenceChart (fun o => P (o.map σ)) (C.reindex (Option.map σ)) J) {N : ℕ}
    (hN : ∀ k, N ≤ k → σ k = σ' k) :
    ConvergenceChart (fun o => P (o.map σ')) (C.reindex (Option.map σ')) J where
  lim := K.lim
  chart k := (K.modStage hN k).1
  toCarrier k := (K.modStage hN k).2
  eventually_embedding := by
    filter_upwards [K.eventually_embedding, eventually_ge_atTop N] with k hk hNk
    exact (K.modStage_iff hN hNk (fun _ b => K.lim.times ⊆ b.1.times ∧
      Function.Injective b.2 ∧ IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 b.1.dim) ∞ b.2)).mpr hk
  metric_tendsto L hL a b hab m ε hε := by
    filter_upwards [K.metric_tendsto L hL a b hab m ε hε, eventually_ge_atTop N] with k hk hNk
    exact (K.modStage_iff hN hNk (fun _ d =>
      ∃ hn : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 d.1.dim) ∞ d.2, ∀ t ∈ Icc a b,
        metricDerivNormSupOn L m (localPullMetric (d.1.metric t) d.2 hn) (K.lim.metric t)
          (K.lim.metric t) < ε)).mpr hk
  converges_iff κ hκ := by
    have hle : ∀ n, N ≤ κ (n + N) := fun n => (Nat.le_add_left N n).trans (hκ.id_le (n + N))
    have hκN : StrictMono (κ ∘ (· + N)) := hκ.comp fun _ _ hab => Nat.add_lt_add_right hab N
    have hfg : (fun o : Option ℕ => (o.map (κ ∘ (· + N))).map σ) =
        fun o => ((o.map (· + N)).map κ).map σ' := by
      funext o
      cases o with
      | none => rfl
      | some n => exact congrArg some (hN _ (hle n))
    refine ConvergesIff.of_tail N (ConvergesIff.reindex_congr (P := P) (C := C) hfg HEq.rfl ?_ ?_
      (K.converges_iff (κ ∘ (· + N)) hκN))
    · refine Function.hfunext rfl fun n n' hn => ?_
      obtain rfl := eq_of_heq hn
      exact ((K.modStage_iff hN (hle n) (fun _ d => HEq d.1 (K.chart (κ (n + N))))).mpr
        HEq.rfl).symm
    · refine Function.hfunext rfl fun n n' hn => ?_
      obtain rfl := eq_of_heq hn
      exact ((K.modStage_iff hN (hle n) (fun _ d => HEq d.2 (K.toCarrier (κ (n + N))))).mpr
        HEq.rfl).symm
  conjugate_tendsto κ hκ := by
    have hle : ∀ n, N ≤ κ (n + N) := fun n => (Nat.le_add_left N n).trans (hκ.id_le (n + N))
    have hκN : StrictMono (κ ∘ (· + N)) := hκ.comp fun _ _ hab => Nat.add_lt_add_right hab N
    have hfg : (fun o : Option ℕ => (o.map (κ ∘ (· + N))).map σ) =
        fun o => ((o.map (· + N)).map κ).map σ' := by
      funext o
      cases o with
      | none => rfl
      | some n => exact congrArg some (hN _ (hle n))
    refine ConjugateTendsto.of_tail N (ConjugateTendsto.reindex_congr (P := P) (C := C) hfg
      HEq.rfl ?_ ?_ (K.conjugate_tendsto (κ ∘ (· + N)) hκN))
    · refine Function.hfunext rfl fun n n' hn => ?_
      obtain rfl := eq_of_heq hn
      exact ((K.modStage_iff hN (hle n) (fun _ d => HEq d.1 (K.chart (κ (n + N))))).mpr
        HEq.rfl).symm
    · refine Function.hfunext rfl fun n n' hn => ?_
      obtain rfl := eq_of_heq hn
      exact ((K.modStage_iff hN (hle n) (fun _ d => HEq d.2 (K.toCarrier (κ (n + N))))).mpr
        HEq.rfl).symm

/-- **Finite modification of the index map** (S-L9 probe l.197, needed by the diagonal in A2): an
atlas member along `σ` gives one along any `σ'` eventually equal to `σ`, with the same limit
chart. The hereditary (c) and (f) survive finite modification (`ofEventuallyEq`). -/
theorem ConvergenceChart.exists_of_eventuallyEq {σ σ' : ℕ → ℕ}
    (h : ∀ᶠ k in atTop, σ k = σ' k)
    (K : ConvergenceChart (fun o => P (o.map σ)) (C.reindex (Option.map σ)) J) :
    ∃ K' : ConvergenceChart (fun o => P (o.map σ')) (C.reindex (Option.map σ')) J,
      K'.lim = K.lim := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact ⟨K.ofEventuallyEq hN, rfl⟩

/-! ## Subsequences of the setting -/

/-- **B7, elementary core** (S-L9 probe l.277, proved there): a property that holds eventually
along a further subsequence of every subsequence holds eventually. -/
theorem eventually_of_forall_subseq {p : ℕ → Prop}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ᶠ k in atTop, p (σ (τ k))) :
    ∀ᶠ n in atTop, p n := by
  by_contra hne
  obtain ⟨σ, hσ, hσp⟩ := Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hne)
  obtain ⟨τ, -, hτ⟩ := h σ hσ
  obtain ⟨k, hk⟩ := hτ.exists
  exact hσp (τ k) hk

open scoped Classical in
/-- **Padding a family along a subsequence**: `y_k` at the index `κ k`, and `x_n` at the indices
outside the range of `κ`. -/
def padSubseq {X : ℕ → Type w} {κ : ℕ → ℕ} (y : ∀ k, X (κ k)) (x : ∀ n, X n) : ∀ n, X n :=
  fun n => if h : ∃ k, κ k = n then h.choose_spec ▸ y h.choose else x n

/-- The padded family is `y` along the subsequence. -/
theorem padSubseq_apply {X : ℕ → Type w} {κ : ℕ → ℕ} (hκ : StrictMono κ) (y : ∀ k, X (κ k))
    (x : ∀ n, X n) (k : ℕ) : padSubseq y x (κ k) = y k := by
  have h : ∃ k', κ k' = κ k := ⟨k, rfl⟩
  have key : ∀ (j : ℕ) (e : κ j = κ k), j = k → (e ▸ y j : X (κ k)) = y k := by
    rintro j e rfl
    rfl
  rw [padSubseq, dite_eq_left h]
  exact key _ _ (hκ.injective h.choose_spec)

/-- The padded family is `x` off the subsequence. -/
theorem padSubseq_of_forall_ne {X : ℕ → Type w} {κ : ℕ → ℕ} (y : ∀ k, X (κ k)) (x : ∀ n, X n)
    {n : ℕ} (hn : ∀ k, κ k ≠ n) : padSubseq y x n = x n := by
  rw [padSubseq, dite_eq_right (not_exists.mpr hn)]

section Smooth

variable {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P}

/-- A regular point lies in its own slice balls of positive radius. -/
theorem mem_regularSliceBall_self {o : Option ℕ} {x : (P o).flow.SpaceTime}
    (hx : x ∈ (P o).flow.regularPart) {r : ℝ} (hr : 0 < r) :
    x ∈ regularSliceBall hI hIn hcompat o x r := by
  rw [regularSliceBall, dite_eq_left hx]
  exact ⟨⟨x, hx⟩, (regularSpacetime hI hIn hcompat o).mem_sliceBall_self hr, rfl⟩

/-- The slice balls of the regular part are monotone in the radius. -/
theorem regularSliceBall_mono {o : Option ℕ} (x : (P o).flow.SpaceTime) {r r' : ℝ}
    (hr : r' ≤ r) :
    regularSliceBall hI hIn hcompat o x r' ⊆ regularSliceBall hI hIn hcompat o x r := by
  unfold regularSliceBall
  split_ifs with hx
  · exact image_mono ((regularSpacetime hI hIn hcompat o).sliceBall_mono _ hr)
  · exact subset_rfl

/-- **The terminal clauses of Definition 9.20 pass to subsequences**: the densities along `κ`,
with the same derivative bounds; `noVanishing` by padding a vanishing family along `κ` with the
witness points themselves (`padSubseq`), which lie in their own balls for large `n`. -/
theorem TerminalClause.comp_strictMono {r : ℝ} {x : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
    (hT : TerminalClause hI hIn hcompat r x) (hr : 0 < r)
    (hreg : ∀ᶠ n in atTop, x n ∈ (P (some n)).flow.regularPart) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) :
    TerminalClause (P := fun o => P (o.map κ)) (fun o => hI (o.map κ)) (fun o => hIn (o.map κ))
      (fun o => hcompat (o.map κ)) r (fun k => x (κ k)) where
  density := by
    obtain ⟨w, hw, hder⟩ := hT.density
    exact ⟨fun k => w (κ k), hκ.tendsto_atTop.eventually hw,
      fun m hm => (hder m hm).imp fun _ hC => hκ.tendsto_atTop.eventually hC⟩
  noVanishing := by
    rintro ⟨r', hr', x', hx', hlim⟩
    refine hT.noVanishing ⟨r', hr', padSubseq x' x, ?_, ?_⟩
    · obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hx'
      filter_upwards [hreg, eventually_ge_atTop (κ k₀)] with n hn hnk
      by_cases hex : ∃ k, κ k = n
      · obtain ⟨k, rfl⟩ := hex
        rw [padSubseq_apply hκ]
        exact hk₀ k (hκ.le_iff_le.mp hnk)
      · rw [padSubseq_of_forall_ne x' x (not_exists.mp hex)]
        exact ⟨hn, mem_regularSliceBall_self hn hr, regularSliceBall_mono _ hr'.2.le⟩
    · refine le_antisymm ?_ bot_le
      calc liminf (fun n => regularBallMass hI hIn hcompat (some n) (padSubseq x' x n) r') atTop
          ≤ liminf ((fun n => regularBallMass hI hIn hcompat (some n) (padSubseq x' x n) r') ∘ κ)
              atTop := hκ.tendsto_atTop.liminf_le_liminf_comp
        _ = liminf (fun k => regularBallMass hI hIn hcompat (some (κ k)) (x' k) r') atTop := by
            congr 1
            funext k
            simp only [Function.comp_apply, padSubseq_apply hκ]
        _ = 0 := hlim

end Smooth

/-- **Journal Definition 9.20 passes to subsequences** (S-L9 probe l.267): a witness of smooth
convergence at `x_∞` gives one along every subsequence `κ`, with the same scale and the points
`x_{κ k}`. `converges` by `PointConvergesWithin.comp_strictMono`; `regular`, `unscathed`,
`curvature` hold for large indices of the subsequence; `volume` because the `liminf` along a
subsequence is at least the `liminf` (no padding is needed); the terminal clauses by
`TerminalClause.comp_strictMono`. -/
theorem isSmoothAt_comp_strictMono {hI : ∀ o, (P o).times.OrdConnected}
    {hIn : ∀ o, (P o).times.Nontrivial} {hcompat : RegularPartsCompatible P}
    {xInf : (P none).flow.SpaceTime} (hx : IsSmoothAt C J hI hIn hcompat xInf)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    IsSmoothAt (P := fun o => P (o.map κ)) (C.reindex (Option.map κ)) J
      (fun o => hI (o.map κ)) (fun o => hIn (o.map κ)) (fun o => hcompat (o.map κ)) xInf := by
  obtain ⟨w⟩ := hx
  have hκt := hκ.tendsto_atTop
  exact ⟨{ scale := w.scale
           scale_pos := w.scale_pos
           point := fun k => w.point (κ k)
           converges := (pointConvergesWithin_congr (extend_comp κ xInf w.point) J).mp
             (w.converges.comp_strictMono hκ)
           regular := hκt.eventually w.regular
           unscathed := hκt.eventually w.unscathed
           curvature := hκt.eventually w.curvature
           volume := lt_of_lt_of_le w.volume hκt.liminf_le_liminf_comp
           terminal := fun ht =>
             (w.terminal ht).comp_strictMono w.scale_pos w.regular hκ }⟩

/-- **`R*` can only grow along subsequences** (as used at the start of the proof of Thm 9.24,
TeX l.6234–6237): every point of smooth convergence of the sequence is one of every
subsequence. -/
theorem smoothSet_subset_comp_strictMono {hI : ∀ o, (P o).times.OrdConnected}
    {hIn : ∀ o, (P o).times.Nontrivial} {hcompat : RegularPartsCompatible P} {κ : ℕ → ℕ}
    (hκ : StrictMono κ) :
    smoothSet C J hI hIn hcompat ⊆
      smoothSet (P := fun o => P (o.map κ)) (C.reindex (Option.map κ)) J
        (fun o => hI (o.map κ)) (fun o => hIn (o.map κ)) (fun o => hcompat (o.map κ)) :=
  fun _ hx => isSmoothAt_comp_strictMono hx hκ

end Bamler.MetricFlow.SmoothConvergence

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationShrink

/-!
# Smooth realizations of Lemma 9.23 and their chart triples

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`, l.5476–5627).
The embeddings `φ_i : M' × I' → R^i` of the proof come from the regular charts of Definition 9.20,
and the metrics `g'^i` they pull back are the metrics of the local flow limit. The structure
`Lemma923Map.Realization` (`Lemma923MapRealization`) records only the maps `toCarrier k` into the
charts and their distance bounds. This file adds, without changing the type of `Realization`, the
predicate that the maps into the charts are local diffeomorphisms pulling the chart metrics back to
the metrics of the local flow limit, and the chart data of a realization as a point of a sigma
type (R-AIR7 A1). The chart realization `Realization.IsChartRealization` of chart data, its link
`(φ₀ ∘ L.sub, ψ ∘ L.sub, uncast ∘ val ∘ L.domainMap)` and its constructor
`Lemma923Map.exists_chartRealization_of_chartFlows` are in `Lemma923MapRealizationConstruct`,
which imports this file.

## Main definitions

- `Lemma923Map.Realization.IsSmooth`: every map `toCarrier k` of a realization is a local
  diffeomorphism, and on the window it pulls the chart metric at `w` back to the metric
  `L.pullback k (w - τ (L.sub k))` of the local flow limit.
- `Lemma923Map.Realization.chartTriple`: the chart data `(idx k, chart k, toCarrier k)` of a
  realization as one point of a sigma type.
- `Lemma923Map.Realization.TripleIsSmooth`: the `k`-th clause of `IsSmooth` for an arbitrary
  chart triple.

## Main results

- `ChartFlow.isLocalDiffeomorph_uncast`, `ChartFlow.inner_mfderiv_uncast_comp`: the transport
  `uncast` along `castDim` is a local diffeomorphism and an isometry.
- `ballSolution_inner_mfderiv`: the metric of the restricted shifted flow, pulled back by a map
  into the base ball, is the metric of the flow pulled back by the composite with the inclusion.
- `Realization.IsSmooth.restrict`, `Realization.IsSmooth.shrink`: smoothness passes to further
  subsequences and to shrunken realizations.
- `Realization.IsSmooth.isOpenEmbedding_toCarrier`,
  `Realization.IsSmooth.measurableEmbedding_toCarrier`: the maps into the charts of a smooth
  realization are open embeddings, hence measurable embeddings for the Borel structures.
- `Realization.chartTriple_restrict`, `Realization.chartTriple_shrink`,
  `Realization.idx_eq_of_chartTriple_eq`, `Realization.dim_eq_of_chartTriple_eq`: chart triples of
  restrictions and shrinkings, and what an equality of chart triples gives.
- `Realization.isSmooth_of_chartTriple_eq`, `Realization.tripleIsSmooth_mk_iff`: smoothness
  transported along an equality of chart triples, and its clauses for an explicit triple.

## Implementation notes

The equations `chart k = ψ (L.sub k)` and `toCarrier k = uncast ∘ val ∘ L.domainMap k` with chart
data `ψ` are not type-correct: the type of `D.chart k` is `(P (some (D.idx k))).flow.RegularChart`,
and `D.idx k = φ₀ (L.sub k)` holds only propositionally. The chart triple carries all three
equalities at once as one equation in a sigma type, and a statement about `D.chartTriple k` is
transported along it by one rewrite.

`ballSolution_inner_mfderiv` and `tripleIsSmooth_mk_iff` are stated for an abstract manifold and an
abstract base time `τ`: both sides of their uses then match syntactically. Checking the same
identities against the instantiated terms by definitional unfolding (in particular of the time
`w - τ (L.sub k)` inside a metric family) is expensive.
-/

open Set MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

/-! ### The transport `uncast` is a smooth isometry -/

namespace ChartFlow

variable {d n : ℕ}

/-- **`uncast` is a local diffeomorphism** (it is the identity after `subst`). -/
theorem isLocalDiffeomorph_uncast (h : d = n) (c : ChartFlow.{u} d) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 d) ∞ (c.uncast h) := by
  subst h
  exact (Diffeomorph.refl (𝓡 d) c.Carrier ∞).isLocalDiffeomorph

/-- **`uncast` is an isometry**: for any map `f` into the carrier of `c.castDim h`, the metric of
`c` pulled back by `uncast ∘ f` is the metric of `c.castDim h` pulled back by `f`. -/
theorem inner_mfderiv_uncast_comp (h : d = n) (c : ChartFlow.{u} d) (w : ℝ)
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (f : N → (c.castDim h).Carrier) (p : N) (a b : TangentSpace I' p) :
    (c.metric w).inner (c.uncast h (f p)) (mfderiv I' (𝓡 d) (c.uncast h ∘ f) p a)
        (mfderiv I' (𝓡 d) (c.uncast h ∘ f) p b) =
      ((c.castDim h).metric w).inner (f p) (mfderiv I' (𝓡 n) f p a)
        (mfderiv I' (𝓡 n) f p b) := by
  subst h
  rfl

end ChartFlow

/-! ### Local flow limits of chart flows and their maps into the charts -/

section BallSolution

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [SigmaCompactSpace N]

/-- **The metric of the restricted shifted flow `ballSolution`, pulled back**: for any map `f`
into the base ball, the metric of `ballSolution` at `σ` pulled back by `f` is the metric of the
flow at `σ + t₀` pulled back by `val ∘ f` (`ballSolution_metric`,
`SmoothRiemannianMetric.restrictOpen_inner` and `mfderiv_subtypeVal_comp`). -/
theorem ballSolution_inner_mfderiv (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (t₀ : ℝ) (y : N)
    (r τ : ℝ) (hτ : 0 < τ) (σ : ℝ)
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']
    (f : N' → baseBall g t₀ y r) (p : N') (a b : TangentSpace I' p) :
    ((ballSolution g t₀ y r τ hτ).base.metric σ).inner (f p) (mfderiv I' 𝓘(ℝ, E) f p a)
        (mfderiv I' 𝓘(ℝ, E) f p b) =
      (g (σ + t₀)).inner ((Subtype.val ∘ f) p) (mfderiv I' 𝓘(ℝ, E) (Subtype.val ∘ f) p a)
        (mfderiv I' 𝓘(ℝ, E) (Subtype.val ∘ f) p b) := by
  rw [DifferentialGeometry.Topology.mfderiv_subtypeVal_comp]
  rfl

end BallSolution

/-! ### Smooth realizations and chart triples -/

namespace Lemma923Map.Realization

section Generic

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- **The realization is smooth** (R-AIR7 A1, the metric identity in the realization's own terms):
every map `toCarrier k` into the charts is a local diffeomorphism, and at every time `w` of the
window it pulls the chart metric at `w` back to the metric `L.pullback k (w - τ (L.sub k))` of the
local flow limit (the metric `g'^k` of the proof of Lemma 9.23 at the shifted time). -/
def IsSmooth (D : Realization P C J H L τ xInf xs) : Prop :=
  ∀ k, IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 (D.chart k).dim) ∞ (D.toCarrier k) ∧
    ∀ w ∈ Ioo D.lo D.hi, ∀ (p : L.domain) (a b : TangentSpace 𝓘(ℝ, E) p),
      ((D.chart k).metric w).inner (D.toCarrier k p)
          (mfderiv 𝓘(ℝ, E) (𝓡 (D.chart k).dim) (D.toCarrier k) p a)
          (mfderiv 𝓘(ℝ, E) (𝓡 (D.chart k).dim) (D.toCarrier k) p b) =
        (L.pullback k (w - τ (L.sub k))).inner p a b

/-- Smoothness passes to further subsequences. -/
theorem IsSmooth.restrict {D : Realization P C J H L τ xInf xs} (hD : D.IsSmooth) {ρ : ℕ → ℕ}
    (hρ : StrictMono ρ) : (D.restrict ρ hρ).IsSmooth :=
  fun k => hD (ρ k)

/-- Smoothness passes to shrunken realizations. -/
theorem IsSmooth.shrink {D : Realization P C J H L τ xInf xs} (hD : D.IsSmooth) {lo' hi' : ℝ}
    (hlo : D.lo ≤ lo') (hhi : hi' ≤ D.hi) (hT : (xInf.time : ℝ) ∈ Ioo lo' hi')
    {space' : Set L.domain} (hopen : IsOpen space') (hsub : space' ⊆ D.space)
    (hc : (⟨L.center, L.center_mem⟩ : L.domain) ∈ space') :
    (D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).IsSmooth :=
  fun k => ⟨(hD k).1, fun w hw => (hD k).2 w (Ioo_subset_Ioo hlo hhi hw)⟩

/-- **The maps into the charts of a smooth realization are open embeddings**: continuous and open
(local diffeomorphisms) and injective (`injective_toCarrier`). -/
theorem IsSmooth.isOpenEmbedding_toCarrier {D : Realization P C J H L τ xInf xs}
    (hD : D.IsSmooth) (k : ℕ) : IsOpenEmbedding (D.toCarrier k) :=
  .of_continuous_injective_isOpenMap (hD k).1.contMDiff.continuous (D.injective_toCarrier k)
    (hD k).1.isOpenMap

section Measurable

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **The maps into the charts of a smooth realization are measurable embeddings**, for the Borel
structures `borelOf` of the limit domain and of the chart (the measurable structures of the
density hypotheses `hemb`, `hν` of the density positivity step). -/
theorem IsSmooth.measurableEmbedding_toCarrier {D : Realization P C J H L τ xInf xs}
    (hD : D.IsSmooth) (k : ℕ) : MeasurableEmbedding (D.toCarrier k) :=
  haveI := borelSpace_borelOf L.domain
  haveI := borelSpace_borelOf (D.chart k).Carrier
  (hD.isOpenEmbedding_toCarrier k).measurableEmbedding

end Measurable

/-- **The chart triple** `(idx k, chart k, toCarrier k)` of a realization as one point of a sigma
type: the carrier of the link `idx = φ₀ ∘ L.sub`, `chart = ψ ∘ L.sub`,
`toCarrier = uncast ∘ val ∘ L.domainMap` with the chart data, whose last two equations are not
type-correct on their own. -/
def chartTriple (D : Realization P C J H L τ xInf xs) (k : ℕ) :
    Σ m : ℕ, Σ φ : (P (some m)).flow.RegularChart, L.domain → φ.Carrier :=
  ⟨D.idx k, D.chart k, D.toCarrier k⟩

/-- The chart triples of a restriction are those of the realization along the subsequence. -/
@[simp] theorem chartTriple_restrict (D : Realization P C J H L τ xInf xs) {ρ : ℕ → ℕ}
    (hρ : StrictMono ρ) (k : ℕ) : (D.restrict ρ hρ).chartTriple k = D.chartTriple (ρ k) :=
  rfl

/-- The chart triples of a shrunken realization are those of the realization. -/
@[simp] theorem chartTriple_shrink (D : Realization P C J H L τ xInf xs) {lo' hi' : ℝ}
    (hlo : D.lo ≤ lo') (hhi : hi' ≤ D.hi) (hT : (xInf.time : ℝ) ∈ Ioo lo' hi')
    {space' : Set L.domain} (hopen : IsOpen space') (hsub : space' ⊆ D.space)
    (hc : (⟨L.center, L.center_mem⟩ : L.domain) ∈ space') (k : ℕ) :
    (D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).chartTriple k = D.chartTriple k :=
  rfl

/-- An equality of chart triples gives the subsequence index. -/
theorem idx_eq_of_chartTriple_eq {D : Realization P C J H L τ xInf xs} {k m : ℕ}
    {φ : (P (some m)).flow.RegularChart} {χ : L.domain → φ.Carrier}
    (h : D.chartTriple k = ⟨m, φ, χ⟩) : D.idx k = m :=
  congrArg Sigma.fst h

/-- An equality of chart triples gives the dimension of the chart. -/
theorem dim_eq_of_chartTriple_eq {D : Realization P C J H L τ xInf xs} {k m : ℕ}
    {φ : (P (some m)).flow.RegularChart} {χ : L.domain → φ.Carrier}
    (h : D.chartTriple k = ⟨m, φ, χ⟩) : (D.chart k).dim = φ.dim :=
  congrArg (fun x : Σ m : ℕ, Σ φ : (P (some m)).flow.RegularChart, L.domain → φ.Carrier =>
    x.2.1.dim) h

/-- The `k`-th clause of `IsSmooth` for an arbitrary chart triple `x`: the map `x.2.2` into the
chart `x.2.1` is a local diffeomorphism pulling the chart metric at `w` back to
`L.pullback k (w - τ (L.sub k))` on the window. -/
def TripleIsSmooth (D : Realization P C J H L τ xInf xs) (k : ℕ)
    (x : Σ m : ℕ, Σ φ : (P (some m)).flow.RegularChart, L.domain → φ.Carrier) : Prop :=
  IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 x.2.1.dim) ∞ x.2.2 ∧
    ∀ w ∈ Ioo D.lo D.hi, ∀ (p : L.domain) (a b : TangentSpace 𝓘(ℝ, E) p),
      (x.2.1.metric w).inner (x.2.2 p) (mfderiv 𝓘(ℝ, E) (𝓡 x.2.1.dim) x.2.2 p a)
          (mfderiv 𝓘(ℝ, E) (𝓡 x.2.1.dim) x.2.2 p b) =
        (L.pullback k (w - τ (L.sub k))).inner p a b

/-- `TripleIsSmooth` of an explicit triple `⟨m, φ, χ⟩`, with the projections of the triple
reduced. -/
theorem tripleIsSmooth_mk_iff (D : Realization P C J H L τ xInf xs) (k : ℕ) {m : ℕ}
    (φ : (P (some m)).flow.RegularChart) (χ : L.domain → φ.Carrier) :
    D.TripleIsSmooth k ⟨m, φ, χ⟩ ↔
      IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 φ.dim) ∞ χ ∧
        ∀ w ∈ Ioo D.lo D.hi, ∀ (p : L.domain) (a b : TangentSpace 𝓘(ℝ, E) p),
          (φ.metric w).inner (χ p) (mfderiv 𝓘(ℝ, E) (𝓡 φ.dim) χ p a)
              (mfderiv 𝓘(ℝ, E) (𝓡 φ.dim) χ p b) =
            (L.pullback k (w - τ (L.sub k))).inner p a b :=
  Iff.rfl

/-- `IsSmooth` is `TripleIsSmooth` of the chart triples. -/
theorem isSmooth_iff (D : Realization P C J H L τ xInf xs) :
    D.IsSmooth ↔ ∀ k, D.TripleIsSmooth k (D.chartTriple k) :=
  Iff.rfl

/-- **Smoothness along the link**: if the chart triples of `D` are triples `x k` satisfying the
clauses of `IsSmooth`, then `D` is smooth. -/
theorem isSmooth_of_chartTriple_eq (D : Realization P C J H L τ xInf xs)
    (x : ℕ → Σ m : ℕ, Σ φ : (P (some m)).flow.RegularChart, L.domain → φ.Carrier)
    (hx : ∀ k, D.chartTriple k = x k) (h : ∀ k, D.TripleIsSmooth k (x k)) : D.IsSmooth :=
  (D.isSmooth_iff).2 fun k => (hx k) ▸ h k

end Generic

end Lemma923Map.Realization

end Bamler.MetricFlow.SmoothConvergence

end

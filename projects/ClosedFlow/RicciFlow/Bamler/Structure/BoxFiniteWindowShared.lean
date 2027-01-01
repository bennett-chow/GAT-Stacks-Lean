/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216Closure
import RicciFlow.Bamler.Structure.Box218Closure

/-! # Finite `T_∞`: one shared window bridge for `hFinBridge`, `hFinStar` and `hfin`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the setting of Subsection 2.3 (l.640–671,
`T_∞ ∈ (0, ∞]`), the reduction at l.7393 / l.7476 ("we may assume that the metric flow `𝒳` …
is obtained as a limit of Ricci flows that are defined at time `0`"), and Section 15, whose
limit is taken over `I_∞ = (-T_∞, 0]` (l.4484) and whose Theorems 15.60 / 15.69 are stated for
that `I_∞` (l.5454, l.5582: "or more generally, that `I_∞ = (-T_∞, 0]`").

## What the three binders share

* `hFinBridge` (`NoncollapsedRFLimitRowBridgeFiniteStatement n`): bridge rows of window length
  `> S` and a limit over `(-S, 0]` (`IsLimitRowSlabLimitOn`) identified with `L` on `(-S, 0)`,
  for `1 < S < T_∞`.
* `hFinStar` (`Box216FiniteStarStatement`) and `hfin` (`Box218SolitonFiniteStatement`): the
  `T_∞ < ∞` cases of 2.16 and 2.18. Both need such a window limit, the 15.60 resp. 15.69 sibling
  over `IsLimitRowSlabLimitOn`, transport through `RowBridgeIdentificationOn`, and (as designed
  in their docstrings) a gluing over `S ↗ T_∞`.

The shared object is the window limit. It is stated once here,
`BoxFiniteWindowSharedStatement n`, with two parameters: the limit window `S` and the row lower
bound `S' ≤ S`. With `S' = S < T_∞` it **is** `hFinBridge`. With `S = T_∞ < ∞` (and any
`1 < S' < T_∞`) it is a **single** limit over Bamler's `I_∞ = (-T_∞, 0]` identified with `L` on
all of `(-T_∞, 0) = L.limit.times`: the rows' windows `ε_k⁻¹` exceed `S'` and are chosen with
`ε_k⁻¹ → T_∞` (possible since `T_i + t'ᵢ → T_∞`), so every compact interval of `(-T_∞, 0]` lies
eventually in the slab domains, which is all `ConvergesWithinOnCompacts` asks. This removes the
gluing over `S ↗ T_∞` from both `hFinStar` and `hfin`: 15.60 / 15.69 are applied once, on
`I_∞ = (-T_∞, 0]`, exactly as in the source.

## Closers (this file)

* `noncollapsedRFLimitRowBridgeFinite_of_shared`: `hFinBridge` ⇐ shared (no residue).
* `box216FiniteStar_of_shared`: `hFinStar` ⇐ shared + `Box216StarWindowStatement` (15.60 sibling
  on `(-T_∞, 0]` + Claim l.7536–7560 + the static identification, `1 < T_∞`) +
  `Box216StarRescaleStatement` (`T_∞ ≤ 1` by parabolic rescaling).
* `box218SolitonFinite_of_shared`: `hfin` ⇐ shared + `Box218SolitonWindowStatement` (15.69
  sibling on `(-T_∞, 0]` + soliton transport, `1 < T_∞`) + `Box218SolitonRescaleStatement`.
* `boxFiniteWindowShared_of_children`: shared ⇐ frozen (a) `RowBridgeTimeShiftStatement` (already
  stated for every `T_∞`) + (e′) `RowBridgeEntropyWindowStatement` + (b′)
  `RowBridgeLimitWindowStatement`.

`LimitRow.tolerance ∈ (0, 1)` forces windows longer than `1`, hence `1 < S'`; the case
`T_∞ ≤ 1` is the rescaling child of each box.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## The shared window bridge -/

/-- **Shared: the finite-window bridge** (Bamler III, l.7393 / l.7476 with the limit over
`I_∞ = (-S, 0]`, l.4484). For `1 < S' ≤ S` with `S' < T_∞` and `S ≤ T_∞`: row points
`(x'ᵢ, t'ᵢ) → x_∞` within `L.C`, bridge rows along `σ` of window length `ε_k⁻¹ > S'` with
`𝒩_{x'_{σk}, t'_{σk}}(1) ≥ -Y`, and `(φ, R, C)` a limit of the bridge rows over `(-S, 0]`
identified with `L` on `(-S, 0)`.
*Why true:* as for `T_∞ = ∞` (`noncollapsedRFLimitRowBridge_of_children`): (a) Lemma 19.1 with
the diagonal argument gives `t'ᵢ ↗ 0`, `x'ᵢ` (frozen, every `T_∞`); the entropy bound at scale
`1` holds since `T_∞ ≥ S' > 1` (child (e′)); choose `ε_k⁻¹ ∈ (S', T_{σk} + t'_{σk})` with
`ε_k⁻¹ → S` when `S = T_∞` (constant `> S` when `S < T_∞`); `R` is `L.limit` restricted to
`(-S, 0)` extended by `𝒳_0 = {x_max}`, `ν_{x_max;t} = μ_{∞,t}` (l.647–648), the identification
the identity, and the slab pairs converge on compacts of `(-S, 0]` as in child (b) (child (b′)). -/
def BoxFiniteWindowSharedStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (Tinf : ℝ≥0∞) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (S S' : ℝ), 1 < S' →
    S' ≤ S → ENNReal.ofReal S' < Tinf → ENNReal.ofReal S ≤ Tinf →
    ∃ (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
      (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
      L.ConvergesToFinal t' x' ∧
      ∃ (Y : ℝ) (σ : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
        (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
          limitTimes (L.toSmoothSeq.T (σ k)))
        (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
          (t' (σ k)) (x' (σ k)).val),
        StrictMono σ ∧ (∀ k, S' < (ε k)⁻¹) ∧
        ∃ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
          (C : MetricFlow.Correspondence.{0, 0}
            (fun o => (varyingFamily
              (I := fun k => Icc (L.bridgeRows Y σ t' x' ε hε hwin hent (φ k)).shiftStart 0)
              (fun k => (L.bridgeRows Y σ t' x' ε hε hwin hent (φ k)).slabPair) R o).flow)
            (Ioc (-S) 0)),
          IsLimitRowSlabLimitOn (L.bridgeRows Y σ t' x' ε hε hwin hent) φ (Ioc (-S) 0) R C ∧
            Nonempty (RowBridgeIdentificationOn L R S)

/-! ## Children of the shared bridge -/

/-- **Child (e′): the entropy bound at scale `1`, for `T_∞ > 1`** (sibling of
`RowBridgeEntropyStatement`, which is frozen for `T_∞ = ∞`). For row points converging to
`x_∞`, `𝒩_{x'ᵢ,t'ᵢ}(1) ≥ -Y` eventually.
*Why true:* by Theorem 2.14 (l.669–671, Theorem 2.10 with `x'_∞ = x_∞`) and (2.13),
`𝒩_{x'ᵢ,t'ᵢ}(τ₀) ≥ -Y₀ - 1` eventually (`τ₀ < T_i`, so `τ₀ ≤ T_∞`). If `τ₀ ≥ 1`, monotonicity.
If `τ₀ < 1`: on `[t'ᵢ - 1, t'ᵢ] ⊂ (-T_i, 0)` (eventually, as `T_i + t'ᵢ → T_∞ > 1`) the maximum
principle gives `R ≥ -n / (2(t + T_i)) ≥ -n / (2 (T_i + t'ᵢ - 1))`, bounded below uniformly, and
Bamler I, Cor 5.11 gives `𝒩(1) ≥ 𝒩(τ₀) - C(n, T_∞) log(1/τ₀)`. Same argument as (e), with the
lower bound of `R` uniform instead of tending to `0`. -/
def RowBridgeEntropyWindowStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (Tinf : ℝ≥0∞) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf), ENNReal.ofReal 1 < Tinf →
    ∀ (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
      (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
      L.ConvergesToFinal t' x' →
      ∃ Y : ℝ, ∀ᶠ i in atTop,
        -Y ≤ pointedNashEntropy (L.g i) (L.K i) ((t' i : ℝ) - 1) (t' i) (x' i).val

/-- **Child (b′): rows and the limit over `(-S, 0]`** (sibling of `RowBridgeLimitStatement` over
`IsLimitRowSlabLimitOn`, with the row selection inside). For row points converging to `x_∞` with
an eventual entropy bound at scale `1`, and `1 < S' ≤ S`, `S' < T_∞`, `S ≤ T_∞`: a subsequence
`σ`, tolerances with `ε_k⁻¹ > S'`, admissible windows, and a limit over `(-S, 0]` identified
with `L` on `(-S, 0)`.
*Why true:* selection: `T_i + t'ᵢ → T_∞ > S'` (`t'ᵢ → 0`), so a subsequence admits
`ε_k⁻¹ ∈ (S', T_{σk} + t'_{σk})`, chosen with `ε_k⁻¹ → S` if `S = T_∞` and `ε_k⁻¹ = S''` with
`S < S'' < T_∞` otherwise (`ε_k < 1` as `S' > 1`). Limit: `R` = `L.limit` on `(-S, 0)` extended
by `x_max` at time `0` (l.647–648), `H_n`-concentrated (`Var(μ_{∞,s}) ≤ H_n |s|` by lower
semicontinuity), Dirac terminal slice, identification the identity; the slab pairs are the time
shifts by `t'ᵢ → 0` of the kernel pairs `(g_i, ν_{x'ᵢ,t'ᵢ})`, which converge within `L.C` on
compacts of `(-T_∞, 0)` (`ConvergesToFinal`), and every compact `[a, b] ⊂ (-S, 0]` lies
eventually in `[-ε_k⁻¹, 0]`; glue the time-`0` slice to `L.C`, `φ = id`. -/
def RowBridgeLimitWindowStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (Tinf : ℝ≥0∞) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (S S' : ℝ), 1 < S' →
    S' ≤ S → ENNReal.ofReal S' < Tinf → ENNReal.ofReal S ≤ Tinf →
    ∀ (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
      (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
      L.ConvergesToFinal t' x' → ∀ Y : ℝ, (∀ᶠ i in atTop,
        -Y ≤ pointedNashEntropy (L.g i) (L.K i) ((t' i : ℝ) - 1) (t' i) (x' i).val) →
      ∃ (σ : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
        (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
          limitTimes (L.toSmoothSeq.T (σ k)))
        (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
          (t' (σ k)) (x' (σ k)).val),
        StrictMono σ ∧ (∀ k, S' < (ε k)⁻¹) ∧
        ∃ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
          (C : MetricFlow.Correspondence.{0, 0}
            (fun o => (varyingFamily
              (I := fun k => Icc (L.bridgeRows Y σ t' x' ε hε hwin hent (φ k)).shiftStart 0)
              (fun k => (L.bridgeRows Y σ t' x' ε hε hwin hent (φ k)).slabPair) R o).flow)
            (Ioc (-S) 0)),
          IsLimitRowSlabLimitOn (L.bridgeRows Y σ t' x' ε hε hwin hent) φ (Ioc (-S) 0) R C ∧
            Nonempty (RowBridgeIdentificationOn L R S)

/-- **The shared window bridge over its children**: frozen (a) `RowBridgeTimeShiftStatement`,
(e′) and (b′). -/
theorem boxFiniteWindowShared_of_children {n : ℕ} [NeZero n]
    (ha : RowBridgeTimeShiftStatement n) (he : RowBridgeEntropyWindowStatement n)
    (hb : RowBridgeLimitWindowStatement n) : BoxFiniteWindowSharedStatement n := by
  intro Y₀ τ₀ Tinf L S S' hS' hSS' hS'T hST
  obtain ⟨t', x', hconv, -⟩ := ha Y₀ τ₀ Tinf L
  have h1 : ENNReal.ofReal 1 < Tinf :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hS'.le) hS'T
  obtain ⟨Y, hY⟩ := he Y₀ τ₀ Tinf L h1 t' x' hconv
  obtain ⟨σ, ε, hε, hwin, hent, hσ, hεS, φ, R, C, hZ, hι⟩ :=
    hb Y₀ τ₀ Tinf L S S' hS' hSS' hS'T hST t' x' hconv Y hY
  exact ⟨t', x', hconv, Y, σ, ε, hε, hwin, hent, hσ, hεS, φ, R, C, hZ, hι⟩

/-! ## `hFinBridge` -/

/-- **`hFinBridge` from the shared bridge** (`S' = S`). -/
theorem noncollapsedRFLimitRowBridgeFinite_of_shared {n : ℕ} [NeZero n]
    (hsh : BoxFiniteWindowSharedStatement n) : NoncollapsedRFLimitRowBridgeFiniteStatement n :=
  fun Y₀ τ₀ Tinf L S hS hST => hsh Y₀ τ₀ Tinf L S S hS le_rfl hST hST.le

/-! ## Per-box residues -/

/-- **Residue of `hFinStar`, `1 < T_∞ < ∞`: Theorem 15.60 on `I_∞ = (-T_∞, 0]` and the static
identification.** For a window limit over `(-T_∞, 0]` of bridge rows (rows of window length
`> 1`), identified with `L` on `(-T_∞, 0)`, `Ric = 0` on `ℛ` of `L` gives `Box216Star L`.
*Source:* l.7535–7566 with Theorem 15.60 in its case `I_∞ = (-T_∞, 0]` (l.5454).
*Why true:* the Claim l.7536–7560 holds on compact subintervals of `(-T_∞, 0)` (its proof uses
`Prop_improved_L2` on `[T₁', T₂'] ⊂ (-T_∞, 0)` only), so 15.60 gives `Ric = 0`, the kernel
identity, a static chart and the completion property on every window `(a, 0)`, `a > -T_∞`, of
`R`; the static model and `ℛ*_X` are built as in `Box216BridgeStarStatement` (steps (i)–(iv)),
and the identification `ι.iso`, defined on all of `(-T_∞, 0) = L.limit.times`, transports them
to `L` (step (v)); no gluing over windows is needed. -/
def Box216StarWindowStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    Tinf ≠ ⊤ → 1 < Tinf.toReal → L.regSpacetime.IsRicciFlat →
    ∀ (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
      (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
      L.ConvergesToFinal t' x' →
      ∀ (Y : ℝ) (σ : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
        (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
          limitTimes (L.toSmoothSeq.T (σ k)))
        (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
          (t' (σ k)) (x' (σ k)).val),
        StrictMono σ →
        ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-Tinf.toReal) 0))
          (C : MetricFlow.Correspondence.{0, 0}
            (fun o => (varyingFamily
              (I := fun k => Icc (L.bridgeRows Y σ t' x' ε hε hwin hent (φ k)).shiftStart 0)
              (fun k => (L.bridgeRows Y σ t' x' ε hε hwin hent (φ k)).slabPair) R o).flow)
            (Ioc (-Tinf.toReal) 0)),
          IsLimitRowSlabLimitOn (L.bridgeRows Y σ t' x' ε hε hwin hent) φ
            (Ioc (-Tinf.toReal) 0) R C →
          RowBridgeIdentificationOn L R Tinf.toReal → Nonempty (Box216Star L)

/-- **Residue of `hFinStar`, `T_∞ ≤ 1`: parabolic rescaling.** If every `L` with `1 < T_∞ < ∞`
and `Ric = 0` on `ℛ` has a `Box216Star`, then so does every `L` with `T_∞ < ∞`.
*Why true:* for `T_∞ ≤ 1` rescale the rows by `g'_{i,t} = λ⁻² g_{i, λ² t}` with
`λ⁻² = 2 / T_∞`: the result is a noncollapsed limit setting with `T'_∞ = 2`, `τ'₀ = λ⁻² τ₀`,
the same `Y₀` (the Nash entropy is scale invariant), whose limit is the parabolic rescaling of
`L.limit` (Bamler II, `𝔽`-convergence commutes with parabolic rescaling); `Ric = 0` on `ℛ` is
scale invariant, and a `Box216Star` of the rescaled limit gives one of `L` with `X` rescaled by
`λ` (`d_t = d` becomes `λ d`, `g_X` becomes `λ² g_X`). -/
def Box216StarRescaleStatement : Prop :=
  (∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    Tinf ≠ ⊤ → 1 < Tinf.toReal → L.regSpacetime.IsRicciFlat → Nonempty (Box216Star L)) →
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    Tinf ≠ ⊤ → L.regSpacetime.IsRicciFlat → Nonempty (Box216Star L)

/-- **Residue of `hfin`, `1 < T_∞ < ∞`: Theorem 15.69 on `I_∞ = (-T_∞, 0]` and transport.** For
a window limit over `(-T_∞, 0]` of bridge rows, identified with `L` on `(-T_∞, 0)`, constant
`𝒩_{x_∞} ≡ W` on `(0, T_∞)` makes `(L.flow, μ_∞)` a metric soliton.
*Source:* l.7651 with Theorem 15.69 in its second case `I_∞ = (-T_∞, 0]`, `𝒩_{x_∞}` constant on
`(0, T_∞)` (l.5582, proof l.5607 ff.).
*Why true:* the Nash transport of (c1) through `ι` (now on all of `(-T_∞, 0)`) makes
`𝒩_{x₀} ≡ W` at the final point `x₀` of `R`; 15.69 gives a metric soliton on `R` restricted to
`(-T_∞, 0)`; composing its slice maps with `(ι.iso.slice t)⁻¹`, which carries kernels and, by
`map_probability`, the measures, gives a soliton model of `(L.flow, μ_∞)` (as (c3)); the time
set `(-T_∞, 0)` satisfies `IsSolitonTimes`. No gluing over windows is needed. -/
def Box218SolitonWindowStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (W : ℝ), Tinf ≠ ⊤ → 1 < Tinf.toReal →
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
      (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
      L.ConvergesToFinal t' x' →
      ∀ (Y : ℝ) (σ : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
        (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
          limitTimes (L.toSmoothSeq.T (σ k)))
        (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
          (t' (σ k)) (x' (σ k)).val),
        StrictMono σ →
        ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-Tinf.toReal) 0))
          (C : MetricFlow.Correspondence.{0, 0}
            (fun o => (varyingFamily
              (I := fun k => Icc (L.bridgeRows Y σ t' x' ε hε hwin hent (φ k)).shiftStart 0)
              (fun k => (L.bridgeRows Y σ t' x' ε hε hwin hent (φ k)).slabPair) R o).flow)
            (Ioc (-Tinf.toReal) 0)),
          IsLimitRowSlabLimitOn (L.bridgeRows Y σ t' x' ε hε hwin hent) φ
            (Ioc (-Tinf.toReal) 0) R C →
          RowBridgeIdentificationOn L R Tinf.toReal →
          IsMetricSoliton L.flow L.limit.conjugate

/-- **Residue of `hfin`, `T_∞ ≤ 1`: parabolic rescaling.** If the soliton conclusion holds for
every `L` with `1 < T_∞ < ∞`, it holds for every `L` with `T_∞ < ∞`.
*Why true:* rescale as in `Box216StarRescaleStatement` (`T'_∞ = 2`); `𝒩_{x_∞}` is scale
invariant (`𝒩'(τ) = 𝒩(λ² τ)`), so it is constant on `(0, 2)`; a soliton model `(X', φ'_t)` of
the rescaled limit gives one of `(L.flow, μ_∞)` with `X = X'`, `φ_t = φ'_{λ⁻² t}` (the factor
`√|t|` is compatible: `√|λ⁻² t| = λ⁻¹ √|t|` and `d_t = λ d'_{λ⁻²t}`), and the same model
measures (`log(s/t)` is scale invariant). -/
def Box218SolitonRescaleStatement : Prop :=
  (∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (W : ℝ), Tinf ≠ ⊤ → 1 < Tinf.toReal →
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    IsMetricSoliton L.flow L.limit.conjugate) →
  Box218SolitonFiniteStatement

/-! ## Closers -/

/-- For `1 < T_∞ < ∞`, the shared bridge at `S = T_∞`, `S' = (1 + T_∞) / 2`. -/
theorem exists_fullWindow_of_shared {n : ℕ} [NeZero n] (hsh : BoxFiniteWindowSharedStatement n)
    {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (hT : Tinf ≠ ⊤)
    (h1 : 1 < Tinf.toReal) :
    ∃ (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
      (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
      L.ConvergesToFinal t' x' ∧
      ∃ (Y : ℝ) (σ : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
        (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
          limitTimes (L.toSmoothSeq.T (σ k)))
        (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
          (t' (σ k)) (x' (σ k)).val),
        StrictMono σ ∧
        ∃ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-Tinf.toReal) 0))
          (C : MetricFlow.Correspondence.{0, 0}
            (fun o => (varyingFamily
              (I := fun k => Icc (L.bridgeRows Y σ t' x' ε hε hwin hent (φ k)).shiftStart 0)
              (fun k => (L.bridgeRows Y σ t' x' ε hε hwin hent (φ k)).slabPair) R o).flow)
            (Ioc (-Tinf.toReal) 0)),
          IsLimitRowSlabLimitOn (L.bridgeRows Y σ t' x' ε hε hwin hent) φ
            (Ioc (-Tinf.toReal) 0) R C ∧
            Nonempty (RowBridgeIdentificationOn L R Tinf.toReal) := by
  have hTT : ENNReal.ofReal Tinf.toReal = Tinf := ENNReal.ofReal_toReal hT
  have hS'T : ENNReal.ofReal ((1 + Tinf.toReal) / 2) < Tinf :=
    lt_of_lt_of_eq ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hTT
  obtain ⟨t', x', hconv, Y, σ, ε, hε, hwin, hent, hσ, -, φ, R, C, hZ, hι⟩ :=
    hsh Y₀ τ₀ Tinf L Tinf.toReal ((1 + Tinf.toReal) / 2) (by linarith) (by linarith) hS'T
      hTT.le
  exact ⟨t', x', hconv, Y, σ, ε, hε, hwin, hent, hσ, φ, R, C, hZ, hι⟩

/-- **`hFinStar` from the shared bridge** and the two residues. The hypothesis `hFinBridge` of
`Box216FiniteStarStatement` is not used: the shared bridge at `S = T_∞` replaces the gluing over
`S ↗ T_∞`. -/
theorem box216FiniteStar_of_shared
    (hsh : ∀ (n : ℕ) [NeZero n], BoxFiniteWindowSharedStatement n)
    (hwin : Box216StarWindowStatement) (hres : Box216StarRescaleStatement) :
    Box216FiniteStarStatement := by
  intro n _ _ Y₀ τ₀ Tinf L hT hRic
  refine hres ?_ L hT hRic
  intro n _ Y₀ τ₀ Tinf L hT h1 hRic
  obtain ⟨t', x', hconv, Y, σ, ε, hε, hw, hent, hσ, φ, R, C, hZ, ⟨ι⟩⟩ :=
    exists_fullWindow_of_shared (hsh n) L hT h1
  exact hwin L hT h1 hRic t' x' hconv Y σ ε hε hw hent hσ φ R C hZ ι

/-- **`hfin` (2.18 and 2.18(e)) from the shared bridge** and the two residues. -/
theorem box218SolitonFinite_of_shared
    (hsh : ∀ (n : ℕ) [NeZero n], BoxFiniteWindowSharedStatement n)
    (hwin : Box218SolitonWindowStatement) (hres : Box218SolitonRescaleStatement) :
    Box218SolitonFiniteStatement := by
  refine hres ?_
  intro n _ Y₀ τ₀ Tinf L W hT h1 hW
  obtain ⟨t', x', hconv, Y, σ, ε, hε, hw, hent, hσ, φ, R, C, hZ, ⟨ι⟩⟩ :=
    exists_fullWindow_of_shared (hsh n) L hT h1
  exact hwin L W hT h1 hW t' x' hconv Y σ ε hε hw hent hσ φ R C hZ ι

/-- **All three finite-`T_∞` binders** from the frozen time shift (a) and the six children. -/
theorem boxFiniteWindow_all_of_children
    (ha : ∀ (n : ℕ) [NeZero n], RowBridgeTimeShiftStatement n)
    (he : ∀ (n : ℕ) [NeZero n], RowBridgeEntropyWindowStatement n)
    (hb : ∀ (n : ℕ) [NeZero n], RowBridgeLimitWindowStatement n)
    (h216W : Box216StarWindowStatement) (h216R : Box216StarRescaleStatement)
    (h218W : Box218SolitonWindowStatement) (h218R : Box218SolitonRescaleStatement) :
    (∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRowBridgeFiniteStatement n) ∧
      Box216FiniteStarStatement ∧ Box218SolitonFiniteStatement := by
  have hsh : ∀ (n : ℕ) [NeZero n], BoxFiniteWindowSharedStatement n :=
    fun n _ => boxFiniteWindowShared_of_children (ha n) (he n) (hb n)
  exact ⟨fun n _ => noncollapsedRFLimitRowBridgeFinite_of_shared (hsh n),
    box216FiniteStar_of_shared hsh h216W h216R, box218SolitonFinite_of_shared hsh h218W h218R⟩

end RicciFlow.Bamler.Structure

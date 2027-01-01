/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimit
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting
import RicciFlow.Bamler.Structure.Thm1560Static
import RicciFlow.Bamler.Structure.Thm1569SelfSimilar

/-! # From the §2.3 setting to limit rows (Bamler III, Lemma 19.1 and its reduction)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 19.1 (`Lem_slight_timeshift`,
l.7380–7391), the reduction paragraph after it (l.7393), its use at l.7476 ("we may assume that
the metric flow `𝒳` … is obtained as a limit of Ricci flows that are defined at time `0`"), and
the extension `𝒳_0 = {x_max}`, `ν_{x_max;t} = μ_{∞,t}` of Subsection 2.3 (l.647–648).

## The bridge

Given `L : NoncollapsedRFLimit n Y₀ τ₀ ⊤` (`E = ℝⁿ`, universe `0`):

1. **Time shift** (Lem 19.1 with the diagonal argument): times `t'ᵢ ↗ 0` (`t'ᵢ = -θᵢ`) and points
   `x'ᵢ` whose backward kernels `ν_{x'ᵢ,t'ᵢ}` converge within `L.C` to `μ_∞` on compact
   time-intervals (`L.ConvergesToFinal`), with `𝒩_{x'ᵢ,t'ᵢ}` close to `𝒩_{(μᵢ)}`.
2. **Rows.** `NoncollapsedRFLimit.bridgeRow`: the `i`-th row of `L` itself (metric `g_i`, kernel
   `K_i`, no change of time coordinate), on the closed window `[t'ᵢ - εᵢ⁻¹, t'ᵢ]`, pole
   `(x'ᵢ, t'ᵢ)`, tolerance `εᵢ`. Its slab pair is, by construction of `LimitRow.slabPair`, the
   flow `g_{i, t + t'ᵢ} = g_{i, t - θᵢ}` with the kernel `ν_{x'ᵢ, -θᵢ; t - θᵢ}`, pole time `0`.
3. **Limit and identification.** `R` over `(-∞, 0]` with a correspondence `C` such that
   `IsLimitRowSlabLimit`, and `RowBridgeIdentification L R`: `(-T_∞, 0) ⊆ R.times`, `R` has no
   other negative times, and a flow isometry from `R.flow` restricted to `(-T_∞, 0)` onto
   `L.flow` carrying `R.conjugate` to `L.limit.conjugate`.

`NoncollapsedRFLimitRowBridgeStatement n` packages 1–3, the window settings
(`Thm1569WindowSetting`, which also gives the window binders of `Thm1560Statement`), and is
proved here over the children (a) `RowBridgeTimeShiftStatement`, (e) `RowBridgeEntropyStatement`
and (b) `RowBridgeLimitStatement`. The selection of the subsequence, tolerances and windows is
elementary and proved.

## Transport (c)

* (c1) `RowBridgeNashTransportStatement`: `limitPointedNash R.flow n x₀ τ = L.limitNash τ`.
* (c2) `RowBridgeRicciFlatTransportStatement`: `Ric = 0` on `ℛ_{(a,0)}` of `R` for all `a`
  gives `L.regSpacetime.IsRicciFlat`.
* (c3) `RowBridgeSolitonTransportStatement`: a metric soliton on `R_{<0}` gives one on `L`.
* (c4) `RowBridgeRicciEnergyStatement`: `Ric = 0` on `ℛ` of `L` gives hypothesis (B) of 15.60 for
  the bridge rows (the Claim in the proof of Thm 2.16, l.7536–7560, `Prop_improved_L2`).

Proved consumers: `thm1560_of_rowBridge` (with (c4), the hypothesis `Ric = 0` of Thm 2.16
feeds Thm 15.60 for `R` on every window), `thm1569CaseB_of_limitNash` (the hypothesis of
Thm 2.18 becomes case (b) of 15.69) and `thm1569_of_rowBridge` (15.69 for `R`, and for `Δ ≥ 4`
a metric soliton on `(L.flow, μ_∞)` through (c3)). Not frozen: transport of the static chart,
kernel identities and soliton equations to `L` (no target predicates on `L` yet).

## Mismatches

* **Finite `T_∞`.** `LimitRow` requires `[T - ε⁻¹, T]` inside the row domain, and every
  `LimitRow`-based statement (15.50, 15.60, 15.69) requires `εᵢ → 0` and `R.times = Iic 0`.
  For `T_∞ < ∞` the windows have length `< Tᵢ → T_∞`, so `εᵢ ≥ 1/T_i` does not tend to `0`;
  these statements cannot express finite `T_∞`. The bridge is frozen for `T_∞ = ∞`. The minimal
  add-only generalisation is recorded as `IsLimitRowSlabLimitOn` (a limit over a general time
  set `A`), with the bridge statement `NoncollapsedRFLimitRowBridgeFiniteStatement`; the
  15.60 / 15.69 siblings over `IsLimitRowSlabLimitOn` are not frozen here.
* **Entropy at scale 1.** `LimitRow.entropy` is `𝒩_{p,T}(1) ≥ -Y`; (2.13) is at `τ₀`. For
  `τ₀ ≥ 1` monotonicity of `𝒩` suffices; for `τ₀ < 1` one needs Bamler I, Cor 5.11 with
  `R_min → 0` (`Tᵢ → ∞`). This is the child `RowBridgeEntropyStatement`, with `Y` existential.
* **Tolerance.** `LimitRow.tolerance` is the reciprocal window length here; the splitting maps
  that it is designed for play no role.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Time sets -/

/-- `(-∞, 0)`: `limitTimes ⊤ = Iio 0`. -/
theorem limitTimes_top : limitTimes ⊤ = Iio (0 : ℝ) := by
  ext t
  simp [limitTimes, ENNReal.ofReal_lt_top]

/-- A compact window `[a, b]` with `b < 0` and `-a < T` lies in `(-T, 0)`. -/
theorem Icc_subset_limitTimes {T : ℝ≥0∞} {a b : ℝ} (ha : ENNReal.ofReal (-a) < T)
    (hb : b < 0) : Icc a b ⊆ limitTimes T :=
  fun _ ht => ⟨ht.2.trans_lt hb, (ENNReal.ofReal_le_ofReal (by linarith [ht.1])).trans_lt ha⟩

/-- The closed time interval `[a, b]`, regular on `(a, b)`. -/
def bridgeDomain (a b : ℝ) (hab : a ≤ b) : RealTimeInterval where
  carrier := Icc a b
  regular := Ioo a b
  initial := a
  initial_mem := ⟨le_rfl, hab⟩
  regular_subset := Ioo_subset_Icc_self
  regular_isOpen := isOpen_Ioo
  regular_mem_nhds := fun ht => Icc_mem_nhds ht.1 ht.2

/-! ## The rows -/

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **The `i`-th bridge row**: the row `(M_i, g_i, K_i)` of `L` on the window `[T - ε⁻¹, T]`,
with pole `(x, T)` and tolerance `ε`. Times are original (`LimitRow` translates by `T`). -/
def bridgeRow (Y : ℝ) (i : ℕ) (T ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hwin : Icc (T - ε⁻¹) T ⊆ limitTimes (L.toSmoothSeq.T i)) (x : L.toSmoothSeq.M i)
    (hent : -Y ≤ pointedNashEntropy (L.g i) (L.K i) (T - 1) T x) :
    LimitRow.{0} (EuclideanSpace ℝ (Fin n)) Y where
  M := L.toSmoothSeq.M i
  D := bridgeDomain (T - ε⁻¹) T (by have := inv_pos.mpr hε.1; linarith)
  S := ⟨⟨L.g i⟩⟩
  interval := ordConnected_Icc
  regular := by
    change interior (Icc (T - ε⁻¹) T) ⊆ Ioo (T - ε⁻¹) T
    rw [interior_Icc]
  flow := (L.toSmoothSeq.isRicciFlowOn i).mono hwin
  K := L.K i
  kernel := (L.toSmoothSeq.isKernel i).mono hwin
  p := x
  T := T
  tolerance := ε
  tolerance_mem := hε
  window := by
    change Icc (splittingStart T ε 1) T ⊆ Icc (T - ε⁻¹) T
    simp [splittingStart]
  entropy := hent

/-- **The bridge rows** along a subsequence `σ`, with poles `(x'_{σ k}, t'_{σ k})`. -/
def bridgeRows (Y : ℝ) (σ : ℕ → ℕ) (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)) (ε : ℕ → ℝ)
    (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
    (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
      limitTimes (L.toSmoothSeq.T (σ k)))
    (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
      (t' (σ k)) (x' (σ k)).val) :
    ℕ → LimitRow.{0} (EuclideanSpace ℝ (Fin n)) Y :=
  fun k => L.bridgeRow Y (σ k) (t' (σ k)) (ε k) (hε k) (hwin k) (x' (σ k)).val (hent k)

/-- The bridge rows have tolerances `ε`. -/
@[simp] theorem bridgeRows_tolerance (Y : ℝ) (σ : ℕ → ℕ)
    (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)) (ε : ℕ → ℝ)
    (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
    (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
      limitTimes (L.toSmoothSeq.T (σ k)))
    (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
      (t' (σ k)) (x' (σ k)).val) (k : ℕ) :
    (L.bridgeRows Y σ t' x' ε hε hwin hent k).tolerance = ε k :=
  rfl

end NoncollapsedRFLimit

/-! ## The identification of the limit -/

/-- **The identification of `R_{<0}` with `L.limit`**: `(-T_∞, 0) ⊆ R.times`, `R` has no other
negative times, and a flow isometry from `R.flow` restricted to `(-T_∞, 0)` onto `L.flow`
carrying `R.conjugate` to `μ_∞`. For the extension `𝒳_0 = {x_max}` of l.647 it is the
identity. -/
structure RowBridgeIdentification {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (R : MetricFlowPair.{0} (Iic (0 : ℝ))) where
  /-- `(-T_∞, 0) ⊆ R.times`. -/
  subset : L.limit.times ⊆ R.times
  /-- Every negative time of `R` is a time of `L`. -/
  neg_mem : ∀ t ∈ R.times, t < 0 → t ∈ L.limit.times
  /-- The flow isometry `R.flow|_{(-T_∞,0)} ≅ L.flow`. -/
  iso : FlowIsometry (R.flow.restrict subset) L.flow
  /-- It carries `R.conjugate` to `μ_∞`. -/
  map_probability : ∀ t : L.limit.times,
    ((R.conjugate.probability ⟨t, subset t.2⟩ : Measure (R.flow.Slice ⟨t, subset t.2⟩)).map
      (iso.slice t)) = (L.limit.conjugate.probability t : Measure (L.flow.Slice t))

/-! ## The frozen statements -/

/-- **(a) The time shift: Bamler III, Lemma 19.1 (`Lem_slight_timeshift`, l.7380–7391), with
the diagonal argument of l.7393.** For every `L` there are row times `t'ᵢ = -θᵢ ↗ 0` and points
`x'ᵢ` with `(x'ᵢ, t'ᵢ) → x_∞` within `L.C` (`L.ConvergesToFinal`), and for `τ ∈ (0, T_∞)`,
`𝒩_{x'ᵢ,t'ᵢ}(t'ᵢ + τ) - 𝒩_{(μᵢ)}(τ) → 0` (the lower time is `-τ`, as in the source).
*Why true:* for each row, Lem 19.1 (continuity of the smooth flow on the compact `M_i`, and
`Var(μ_{i,t}) → 0`) gives `tⱼ ↗ 0`, `d_{W_1}(μ_{i,tⱼ}, δ_{x'ⱼ}) → 0` (such points exist since the
variance vanishes), with `sup_{t ∈ I'} d_{W_1}(ν_{x'ⱼ,tⱼ;t}, μ_{i,t}) → 0` and the entropy
difference `→ 0` uniformly on compact `I' ⊂ (-T_i, 0)`. Choosing `j(i)` with both errors below
`1/i` on `I'_i = [-(1 - 1/i) min(T_i, i), -1/i]` and composing with the isometric embeddings of
`L.C` gives the convergence within `L.C` on every compact `[a, b] ⊂ (-T_∞, 0)`. -/
def RowBridgeTimeShiftStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (Tinf : ℝ≥0∞) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∃ (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
      (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
      L.ConvergesToFinal t' x' ∧
      ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf →
        Tendsto (fun i => pointedNashEntropy (L.g i) (L.K i) (-τ) (t' i) (x' i).val -
          L.toSmoothSeq.rowNash i τ) atTop (𝓝 0)

/-- **(e) The entropy bound at scale `1`** (for `LimitRow.entropy`), `T_∞ = ∞`. For row points
converging to `x_∞`, `𝒩_{x'ᵢ,t'ᵢ}(1) ≥ -Y` eventually, for some `Y`.
*Why true:* by the convergence of (a) (with `-τ` replaced by `t'ᵢ - τ`, the difference
`|t'ᵢ| → 0` being absorbed by the continuity of `τ ↦ 𝒩` on compact scales, Bamler I, Thm 5.9)
`𝒩_{x'ᵢ,t'ᵢ}(τ₀) ≥ -Y₀ - 1` eventually. If `τ₀ ≥ 1`, monotonicity gives
`𝒩(1) ≥ 𝒩(τ₀)`. If `τ₀ < 1`: on `(-T_i, 0)`, `R ≥ -n / (2(t + T_i))` (maximum principle on
the compact `M_i`), so `R ≥ R_min,i → 0` on `[t'ᵢ - 1, t'ᵢ]` as `T_i → ∞`, and Bamler I,
Cor 5.11 gives `𝒩(1) ≥ 𝒩(τ₀) - (n/2 - R_min,i) log(1/τ₀)`. Take
`Y = Y₀ + 1 + n log(1/τ₀)`. -/
def RowBridgeEntropyStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤)
    (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
    L.ConvergesToFinal t' x' →
    ∃ Y : ℝ, ∀ᶠ i in atTop,
      -Y ≤ pointedNashEntropy (L.g i) (L.K i) ((t' i : ℝ) - 1) (t' i) (x' i).val

/-- **OFF-ROUTE (2026-11-30):** conditional on time-shift stability for arbitrary `t' → 0`,
which Lemma 19.1 does not give; the bridge uses `RowBridgeTimeShiftLimitStatement` instead.

**(b) The rows and the limit** (the reduction paragraph after Lemma 19.1, l.7393, with
Bamler II, "𝔽-convergence implies convergence within a correspondence"; `T_∞ = ∞`). For row
points converging to `x_∞` and any admissible bridge rows along `σ` with tolerances `→ 0`,
there are `φ`, `R` over `(-∞, 0]` and `C` such that `(φ, R, C)` is a limit-row slab limit of the
bridge rows, and `R_{<0}` is identified with `L.limit`.
*Why true:* take `R` the extension of `L.limit` by `𝒳_0 = {x_max}`, `ν_{x_max;t} = μ_{∞,t}`
(l.647–648; a metric flow pair over `(-∞, 0]`: the reproduction formula is that of the
conjugate heat flow `μ_∞`, and the Dirac has full support), and the identification the
identity. `R` is `H_n`-concentrated (`Var(μ_{∞,s}) ≤ H_n |s|` by lower semicontinuity of the
variance under the `W_1`-convergence within `L.C` of `ν_{x'ᵢ,t'ᵢ;s}`, whose variance is
`≤ H_n (t'ᵢ - s)`), so the bounds of Def 7.1 with `V = 0`, `b = 1`, `r = 1` hold (Dirac
terminal slice; zero left variance limit). The slab pairs of the bridge rows are the time-shifts
by `t'ᵢ → 0` of the kernel pairs `(g_i, ν_{x'ᵢ,t'ᵢ})`; by Lem 19.1 (last display) they are
`𝔽`-close on every compact `I' ⊂ (-∞, 0)` to the kernel pairs, which converge within `L.C`
(`ConvergesToFinal`); at times near `0`, the pole slices `δ_{x'ᵢ}` converge to `δ_{x_max}`.
Gluing the time-`0` slice to `L.C` gives `C` (complete, separable spaces), with `φ = id`. -/
def RowBridgeLimitStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤)
    (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
    L.ConvergesToFinal t' x' →
    ∀ (Y : ℝ) (σ : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
      (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
        limitTimes (L.toSmoothSeq.T (σ k)))
      (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
        (t' (σ k)) (x' (σ k)).val),
      StrictMono σ → Tendsto ε atTop (𝓝 0) →
      ∃ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
        (C : MetricFlow.Correspondence.{0, 0}
          (fun o => (limitRowFamily (L.bridgeRows Y σ t' x' ε hε hwin hent) φ R o).flow)
          (Iic (0 : ℝ))),
        IsLimitRowSlabLimit (L.bridgeRows Y σ t' x' ε hε hwin hent) φ R C ∧
          Nonempty (RowBridgeIdentification L R)

/-- **The bridge from the §2.3 setting to limit rows, `T_∞ = ∞`** (Bamler III, Lemma 19.1 and
l.7393, l.7476). For every `L : NoncollapsedRFLimit n Y₀ τ₀ ⊤` there are row times `t'ᵢ ↗ 0`
and points `x'ᵢ` converging to `x_∞` within `L.C`, an entropy constant `Y`, a subsequence `σ`,
tolerances `εᵢ → 0` with admissible windows, and `(φ, R, C)` such that, for the bridge rows
`Z = L.bridgeRows Y σ t' x' ε …` (the rows of `L` with poles `(x'_{σ k}, t'_{σ k})`):
`IsLimitRowSlabLimit Z φ R C`, the window settings `Thm1569WindowSetting Z φ R C` (which give
the `a, M` binders of `Thm1560Statement`), and `RowBridgeIdentification L R`. -/
def NoncollapsedRFLimitRowBridgeStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤),
    ∃ (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
      (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
      L.ConvergesToFinal t' x' ∧
      ∃ (Y : ℝ) (σ : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
        (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
          limitTimes (L.toSmoothSeq.T (σ k)))
        (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
          (t' (σ k)) (x' (σ k)).val),
        StrictMono σ ∧ Tendsto ε atTop (𝓝 0) ∧
        ∃ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
          (C : MetricFlow.Correspondence.{0, 0}
            (fun o => (limitRowFamily (L.bridgeRows Y σ t' x' ε hε hwin hent) φ R o).flow)
            (Iic (0 : ℝ))),
          IsLimitRowSlabLimit (L.bridgeRows Y σ t' x' ε hε hwin hent) φ R C ∧
            Thm1569WindowSetting (L.bridgeRows Y σ t' x' ε hε hwin hent) φ R C ∧
            Nonempty (RowBridgeIdentification L R)

/-! ## The glue -/

/-- **The elementary selection**: from an eventual entropy bound and `T_i → ∞`, `t'ᵢ → 0`, a
subsequence `σ`, tolerances `ε_k = (k + 2)⁻¹` and windows `[t'_{σ k} - (k + 2), t'_{σ k}]`
inside the row domains. -/
theorem NoncollapsedRFLimit.exists_bridge_selection {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤) (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i))
    (ht' : Tendsto (fun i => (t' i : ℝ)) atTop (𝓝 0)) {Y : ℝ}
    (hY : ∀ᶠ i in atTop,
      -Y ≤ pointedNashEntropy (L.g i) (L.K i) ((t' i : ℝ) - 1) (t' i) (x' i).val) :
    ∃ (σ : ℕ → ℕ) (ε : ℕ → ℝ) (_ : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
      (_ : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
        limitTimes (L.toSmoothSeq.T (σ k)))
      (_ : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
        (t' (σ k)) (x' (σ k)).val),
      StrictMono σ ∧ Tendsto ε atTop (𝓝 0) := by
  have hT : ∀ k : ℕ, ∀ᶠ i in atTop, ENNReal.ofReal ((k : ℝ) + 3) < L.toSmoothSeq.T i :=
    fun k => L.T_tendsto.eventually (lt_mem_nhds ENNReal.ofReal_lt_top)
  have h1 : ∀ᶠ i in atTop, -1 < (t' i : ℝ) := ht'.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨σ, hσ, hP⟩ := extraction_forall_of_eventually fun k => (hT k).and (h1.and hY)
  refine ⟨σ, fun k => ((k : ℝ) + 2)⁻¹, fun k => ⟨by positivity, ?_⟩, fun k => ?_,
    fun k => (hP k).2.2, hσ, ?_⟩
  · exact inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  · rw [inv_inv]
    refine Icc_subset_limitTimes ?_ (t' (σ k)).2.1
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) (hP k).1
    linarith [(hP k).2.1]
  · exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

/-- **The bridge, over its children** (a), (e), (b). -/
theorem noncollapsedRFLimitRowBridge_of_children {n : ℕ} [NeZero n]
    (ha : RowBridgeTimeShiftStatement n) (he : RowBridgeEntropyStatement n)
    (hb : RowBridgeLimitStatement n) : NoncollapsedRFLimitRowBridgeStatement n := by
  intro Y₀ τ₀ L
  obtain ⟨t', x', hconv, -⟩ := ha Y₀ τ₀ ⊤ L
  obtain ⟨Y, hY⟩ := he Y₀ τ₀ L t' x' hconv
  obtain ⟨σ, ε, hε, hwin, hent, hσ, hεt⟩ := L.exists_bridge_selection t' x' hconv.1 hY
  obtain ⟨φ, R, C, hZ, hι⟩ := hb Y₀ τ₀ L t' x' hconv Y σ ε hε hwin hent hσ hεt
  refine ⟨t', x', hconv, Y, σ, ε, hε, hwin, hent, hσ, hεt, φ, R, C, hZ, ?_, hι⟩
  intro a _
  have hlim : Tendsto (fun k => (L.bridgeRows Y σ t' x' ε hε hwin hent k).tolerance) atTop
      (𝓝 0) := hεt
  obtain ⟨N, hN⟩ := hZ.exists_setting_restrict hlim a
  exact ⟨N, hN N le_rfl⟩

/-! ## Transport (c) -/

/-- **(c1) Nash entropy at the final point.** For an identification of `R_{<0}` with `L.limit`,
`R` `H_n`-concentrated with a singleton slice at `0`, and `x₀` its point at time `0`:
`𝒩_{x₀}(τ) = 𝒩_{x_∞}(τ)` (`limitPointedNash` against `L.limitNash`) for `τ ∈ (0, T_∞)`.
*Why true:* `R.conjugate` is a conjugate heat flow defined at `0` with `μ_0 = δ_{x₀}`, so
`μ_s = ν_{x₀;s}` by the reproduction formula; the identification carries it to `μ_{∞,s}`. The
flow isometry maps regular charts to regular charts (`RegularChart.mapFlowIsometry`; a chart of
the restriction to `(-T_∞, 0)` is a chart of `R`, its times being relatively open in `(-∞, 0]`),
so `ℛ_s` and the kernel densities correspond. Finally `K(x₀; z) = ∫ K(y; z) dν_{x₀;-τ/2}(y)`
for `ν_{x₀;-τ}`-a.e. `z ∈ ℛ_{-τ}` (restrict the reproduction formula
`ν_{x₀;-τ} = ∫ ν_{y;-τ} dν_{x₀;-τ/2}(y)` to a chart and use Fubini; Bamler II, Thm 9.12(f)),
which is the density used by `L.limitNash` (l.648, l.670). -/
def RowBridgeNashTransportStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (Tinf : ℝ≥0∞) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (R : MetricFlowPair.{0} (Iic (0 : ℝ))), RowBridgeIdentification L R →
    R.flow.IsHConcentrated (bamlerHn n) → R.HasSingletonSlice 0 →
    ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf →
      limitPointedNash R.flow n x₀ τ = L.limitNash τ

/-- **(c2) `Ric = 0` reaches `L`.** If `Ric = 0` at every chart point of `ℛ_{(a,0)}` of `R` for
every `a`, then `L.regSpacetime` is Ricci-flat.
*Why true:* every chart of `L.regSpacetime` comes from a regular chart of `L.flow`; pulled back
by the identification it is a regular chart of `R.flow` (times in `(-T_∞, 0)`, relatively open
in `(-∞, 0]`) with the same metrics; its points at time `s` lie in `ℛ_{(a,0)}` for `a < s`, and
`metricRicciAt` is the tensor of `ricciTensor`. -/
def RowBridgeRicciFlatTransportStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (Tinf : ℝ≥0∞) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (R : MetricFlowPair.{0} (Iic (0 : ℝ))), RowBridgeIdentification L R →
    (∀ a : ℝ, Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a)) → L.regSpacetime.IsRicciFlat

/-- **(c3) A metric soliton reaches `L`.** A soliton model of `(R_{<0}, R.conjugate)` gives one
of `(L.flow, μ_∞)`.
*Why true:* by `subset` and `neg_mem`, `(R_{<0}).times = (-∞, 0) ∩ R.times = L.limit.times` as
sets, so the soliton time condition transfers; compose the model's slice maps with the inverse
of the flow isometry, which preserves kernels and, by `map_probability`, the measures. -/
def RowBridgeSolitonTransportStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (Tinf : ℝ≥0∞) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (R : MetricFlowPair.{0} (Iic (0 : ℝ))), RowBridgeIdentification L R →
    IsMetricSoliton (thm1569Neg R).flow (thm1569Neg R).conjugate →
    IsMetricSoliton L.flow L.limit.conjugate

/-- **(c4) Hypothesis (B) of 15.60 from `Ric = 0` on `ℛ` of `L`** (the Claim in the proof of
Thm 2.16, l.7536–7560, applied to the bridge rows). *Why true:* the source's proof: by
`Prop_improved_L2` (with the noncollapsing of `L`) `∫∫ R² dν ≤ C` on a slightly larger compact
interval; smooth convergence on `ℛ = ℛ*` with `Ric = 0` there and `ν(𝒮) = 0` give
`∫∫ |R| dν → 0`; then `|Ric|² = □R / 2` against a cutoff `η` gives
`∫∫ |Ric|² dν ≤ -∫ η' ∫ R dν → 0`. The poles `(x'ᵢ, t'ᵢ)` converge to `x_∞` (a), and the
windows `[t'ᵢ + t₁, t'ᵢ + t₂]` lie eventually in a fixed compact subinterval of `(-∞, 0)`. -/
def RowBridgeRicciEnergyStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤)
    (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
    L.ConvergesToFinal t' x' →
    ∀ (Y : ℝ) (σ : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
      (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
        limitTimes (L.toSmoothSeq.T (σ k)))
      (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
        (t' (σ k)) (x' (σ k)).val),
      StrictMono σ → Tendsto ε atTop (𝓝 0) → L.regSpacetime.IsRicciFlat →
      Thm1560RicciEnergyVanishes (L.bridgeRows Y σ t' x' ε hε hwin hent)

/-! ## Consumers -/

/-- `ℛ_{(a,0)}` is empty for `a ≥ 0`. -/
theorem thm1560RicciFlatOn_of_nonneg {I : Set ℝ} (F : MetricFlow.{0} I) {a : ℝ} (ha : 0 ≤ a) :
    Thm1560RicciFlatOn F (thm1550Reg F a) :=
  fun _ _ _ _ hp => absurd (hp.2.1.trans hp.2.2) (not_lt.mpr ha)

/-- **15.60 on the bridge.** With Thm 15.60, Assumption 15.6, (c4) and `Ric = 0` on `ℛ` of `L`
(the hypothesis of Thm 2.16), the conclusions of 15.60 hold for `R` on every window `a < 0`. -/
theorem thm1560_of_rowBridge {n Δ : ℕ} [NeZero n]
    (h1560 : Thm1560Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n Δ)
    (hcsr : CanonicalSplittingRegularity.{0} n Δ) (hB : RowBridgeRicciEnergyStatement n)
    {Y₀ τ₀ : ℝ} (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤) (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)) (hconv : L.ConvergesToFinal t' x')
    (Y : ℝ) (σ : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
    (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
      limitTimes (L.toSmoothSeq.T (σ k)))
    (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
      (t' (σ k)) (x' (σ k)).val)
    (hσ : StrictMono σ) (hεt : Tendsto ε atTop (𝓝 0)) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{0, 0}
      (fun o => (limitRowFamily (L.bridgeRows Y σ t' x' ε hε hwin hent) φ R o).flow)
      (Iic (0 : ℝ)))
    (hZ : IsLimitRowSlabLimit (L.bridgeRows Y σ t' x' ε hε hwin hent) φ R C)
    (hW : Thm1569WindowSetting (L.bridgeRows Y σ t' x' ε hε hwin hent) φ R C)
    (hRic : L.regSpacetime.IsRicciFlat) (a : ℝ) (ha : a < 0) :
    Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) ∧ Thm1560KernelIdentity R.flow a ∧
      (3 ≤ Δ → ∃ c : R.flow.RegularChart, Thm1560StaticChart R.flow a c ∧
        (4 ≤ Δ → Thm1560Completion R.flow c)) := by
  obtain ⟨M, hM, hS⟩ := hW a ha
  exact h1560 (finrank_euclideanSpace_fin) hcsr Y _ hεt
    (hB Y₀ τ₀ L t' x' hconv Y σ ε hε hwin hent hσ hεt hRic) φ R C hZ a M hM hS

/-- **The hypothesis of Thm 2.18 becomes case (b) of 15.69**, through (c1). -/
theorem thm1569CaseB_of_limitNash {n : ℕ} [NeZero n] (hN : RowBridgeNashTransportStatement n)
    {Y₀ τ₀ : ℝ} (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤) (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
    (ι : RowBridgeIdentification L R) (hH : R.flow.IsHConcentrated (bamlerHn n))
    (hs : R.HasSingletonSlice 0) (x₀ : R.flow.SpaceTime) (hx₀ : (x₀.time : ℝ) = 0) (W : ℝ)
    (hW : ∀ τ : ℝ, 0 < τ → L.limitNash τ = W) :
    Thm1569CaseB (EuclideanSpace ℝ (Fin n)) R x₀ W := by
  intro τ hτ
  rw [finrank_euclideanSpace_fin, hN Y₀ τ₀ ⊤ L R ι hH hs x₀ hx₀ τ hτ ENNReal.ofReal_lt_top]
  exact hW τ hτ

/-- **15.69 on the bridge, with transport to `L`.** For any rows `Z` with a limit-row slab limit
`(φ, R, C)` identified with `L` (for instance those of the bridge), Thm 15.69 and the constant
Nash entropy `𝒩_{x_∞} ≡ W` of Thm 2.18 give the conclusions of 15.69 at the final point `x₀` of
`R`, and for `Δ ≥ 4` the metric soliton structure of `(L.flow, μ_∞)`. -/
theorem thm1569_of_rowBridge {n Δ : ℕ} [NeZero n]
    (h1569 : Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n Δ)
    (hcsr : CanonicalSplittingRegularity.{0} n Δ) (hN : RowBridgeNashTransportStatement n)
    (hSol : RowBridgeSolitonTransportStatement n) {Y₀ τ₀ : ℝ}
    (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤) {Y : ℝ}
    (Z : ℕ → LimitRow.{0} (EuclideanSpace ℝ (Fin n)) Y)
    (hZt : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (hZ : IsLimitRowSlabLimit Z φ R C) (hW : Thm1569WindowSetting Z φ R C)
    (ι : RowBridgeIdentification L R) (x₀ : R.flow.SpaceTime) (hx₀ : (x₀.time : ℝ) = 0)
    (W : ℝ) (hconst : ∀ τ : ℝ, 0 < τ → L.limitNash τ = W) :
    (Thm1569SolitonEq R.flow n x₀ ∧ Thm1569ScalarEq R.flow n x₀ W ∧
      Thm1569KernelIdentity R.flow n x₀ ∧ (3 ≤ Δ → Thm1569Complete R.flow n x₀) ∧
      (4 ≤ Δ → Thm1569SolitonStructure R n x₀)) ∧
    (4 ≤ Δ → IsMetricSoliton L.flow L.limit.conjugate) := by
  have hH : R.flow.IsHConcentrated (bamlerHn n) := by
    have h := (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated
    rwa [finrank_euclideanSpace_fin] at h
  have hB := thm1569CaseB_of_limitNash hN L R ι hH hZ.2.2.2.2.1 x₀ hx₀ W hconst
  have h := h1569 (finrank_euclideanSpace_fin) hcsr Y Z hZt φ R C hZ hW x₀ hx₀ W (Or.inr hB)
  exact ⟨h, fun h4 => hSol Y₀ τ₀ ⊤ L R ι
    (thm1569Structure_isMetricSoliton (h.2.2.2.2 h4))⟩

/-! ## Finite `T_∞`: the add-only generalisation (statements only) -/

/-- **A limit-row slab limit over a general time set `A`** (proposed add-only sibling of
`IsLimitRowSlabLimit`, which fixes `A = (-∞, 0]`): the same fields with `R.times = A`. For
finite `T_∞` the intended `A` is `(-S, 0]` with `S < T_∞`, the rows having the constant
tolerance `S'⁻¹`, `S < S' < T_∞`. -/
def IsLimitRowSlabLimitOn {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{0} E Y) (φ : ℕ → ℕ) (A : Set ℝ) (R : MetricFlowPair.{0} A)
    (C : MetricFlow.Correspondence.{0, 0}
      (fun o => (varyingFamily (I := fun k => Icc (Z (φ k)).shiftStart 0)
        (fun k => (Z (φ k)).slabPair) R o).flow) A) : Prop :=
  StrictMono φ ∧ R.times = A ∧ R.flow.IsFutureContinuous ∧
    (∀ J ⊆ A, R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) ∧
    R.HasSingletonSlice 0 ∧
    (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
    ConvergesWithinOnCompacts (varyingFamily (I := fun k => Icc (Z (φ k)).shiftStart 0)
      (fun k => (Z (φ k)).slabPair) R) C ∅

/-- **The identification over a window `(-S, 0)`**: `(-S, 0) ⊆ R.times`, `(-S, 0) ⊆ L.limit.times`,
and a flow isometry over `(-S, 0)` carrying the conjugate flows. -/
structure RowBridgeIdentificationOn {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) {A : Set ℝ} (R : MetricFlowPair.{0} A) (S : ℝ) where
  /-- `(-S, 0) ⊆ R.times`. -/
  subset_left : Ioo (-S) 0 ⊆ R.times
  /-- `(-S, 0) ⊆ L.limit.times`. -/
  subset_right : Ioo (-S) 0 ⊆ L.limit.times
  /-- The flow isometry over `(-S, 0)`. -/
  iso : FlowIsometryOver R.flow L.flow subset_left subset_right
  /-- It carries `R.conjugate` to `μ_∞`. -/
  map_probability : ∀ t : Ioo (-S) (0 : ℝ),
    ((R.conjugate.probability ⟨t, subset_left t.2⟩ :
        Measure (R.flow.Slice ⟨t, subset_left t.2⟩)).map (iso.slice t)) =
      (L.limit.conjugate.probability ⟨t, subset_right t.2⟩ :
        Measure (L.flow.Slice ⟨t, subset_right t.2⟩))

/-- **The bridge for finite `T_∞ > 1`** (statement only; not proved here). For `1 < S < T_∞`
there are bridge rows with the constant tolerance `S'⁻¹` (`S < S' < T_∞`), and a limit over
`(-S, 0]` identified with `L` on `(-S, 0)`. *Why true:* as for `T_∞ = ∞` (children (a), (b)),
with windows of fixed length `S'`; the entropy bound at scale `1 < S` uses Bamler I, Cor 5.11
with `R ≥ -n / (2(t + T_i)) ≥ -n / (2(S'' - S'))` uniformly. `T_∞ ≤ 1` needs a parabolic
rescaling first (`LimitRow.tolerance < 1`). The 15.60 / 15.69 siblings over
`IsLimitRowSlabLimitOn` are not frozen. -/
def NoncollapsedRFLimitRowBridgeFiniteStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (Tinf : ℝ≥0∞) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (S : ℝ), 1 < S →
    ENNReal.ofReal S < Tinf →
    ∃ (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
      (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
      L.ConvergesToFinal t' x' ∧
      ∃ (Y : ℝ) (σ : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
        (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
          limitTimes (L.toSmoothSeq.T (σ k)))
        (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
          (t' (σ k)) (x' (σ k)).val),
        StrictMono σ ∧ (∀ k, S < (ε k)⁻¹) ∧
        ∃ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
          (C : MetricFlow.Correspondence.{0, 0}
            (fun o => (varyingFamily
              (I := fun k => Icc (L.bridgeRows Y σ t' x' ε hε hwin hent (φ k)).shiftStart 0)
              (fun k => (L.bridgeRows Y σ t' x' ε hε hwin hent (φ k)).slabPair) R o).flow)
            (Ioc (-S) 0)),
          IsLimitRowSlabLimitOn (L.bridgeRows Y σ t' x' ε hε hwin hent) φ (Ioc (-S) 0) R C ∧
            Nonempty (RowBridgeIdentificationOn L R S)

end RicciFlow.Bamler.Structure

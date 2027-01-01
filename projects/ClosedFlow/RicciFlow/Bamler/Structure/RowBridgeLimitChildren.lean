/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowBridge
import RicciFlow.Bamler.MetricFlow.PairSingletonTerminalExtension
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair

/-! # Child (b) of the row bridge, over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the extension `𝒳_0 = {x_max}`,
`ν_{x_max;t} = μ_{∞,t}` of Subsection 2.3 (l.647–648), Lemma 19.1 (l.7380–7391) and the
reduction paragraph after it (l.7393). Bamler II, arXiv:2003.07708v2, Remark 5.9 (one-point
extension) and Definition 7.1.

`rowBridgeLimit_of_children` proves `RowBridgeLimitStatement` over three children:

* `RowBridgeLimitVarianceStatement`: `Var(μ_{∞,t}) ≤ H_n |t|` (lower semicontinuity of the
  variance);
* `SingletonExtensionFutureContinuousStatement`: the one-point extension of a future
  continuous pair is future continuous (generic);
* `RowBridgeLimitConvergenceStatement`: the slab pairs of the bridge rows converge, within a
  complete separable correspondence, to any pair `R` over `(-∞, 0]` with a singleton slice at
  `0` identified with `L.limit`.

Proved here, with no further children:

* `R` is the one-point extension of `L.limit` at `0` (`exists_singletonExtension`, Remark 5.9);
  `R.times = (-∞, 0]`, the slice at `0` is a point, and the extension is `H_n`-concentrated
  exactly when `L.limit` is and `Var(μ_{∞,t}) ≤ H_n |t|`;
* the identification `RowBridgeIdentification L R` from the almost-always isometry of the
  extension (`RowBridgeIdentification.ofAEIsometry`), which is defined at every time of `L`;
* the bounds of Definition 7.1 with `V = 0`, `b = 1`, `r = 1` for every `J ⊆ (-∞, 0]`
  (`compactnessBounds_of_singleton_zero`): the terminal slice is a Dirac mass, and the left
  variance limit is `0` by the singleton concentration bound.

## The convergence child

`RowBridgeLimitConvergenceStatement` inherits the caveat recorded in `RowBridgeClosed.lean`:
for arbitrary `t'ᵢ → 0` its proof needs the `𝔽`-closeness, on compacts of `(-∞, 0)`, of the
slab pairs (times shifted by `t'ᵢ`) to the unshifted kernel pairs, which Lemma 19.1 provides
only for the times it chooses. No counterexample is known.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## The children -/

/-- **Child: the variance of `μ_∞`** (Bamler III, l.647–648: `ν_{x_max;t} = μ_{∞,t}` is an
`H_n`-concentrated kernel). For row points converging to `x_∞`,
`Var(μ_{∞,t}) ≤ H_n |t|` for every `t ∈ (-∞, 0)`.
*Why true:* `Var(ν_{x'ᵢ,t'ᵢ;t}) ≤ H_n (t'ᵢ - t)` (Bamler I: smooth Ricci flows on compact
manifolds are `H_n`-concentrated), and `ν_{x'ᵢ,t'ᵢ;t} → μ_{∞,t}` in `W_1` within `L.C` for all
`t` off a set of small measure (`ConvergesToFinal`, Bamler II Def 5.6). The variance
`∫∫ d² dμ dμ` is lower semicontinuous under `W_1`-convergence in a complete separable space,
so the bound holds for a dense set of `t`; the concentration of `L.limit` gives
`Var(μ_s) ≤ Var(μ_t) + H_n (t - s)` for `s < t`, hence every `s`.
*Estimate:* 250–400 lines (the lower semicontinuity under couplings is the bulk). -/
def RowBridgeLimitVarianceStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤)
    (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
    L.ConvergesToFinal t' x' →
    ∀ t : L.limit.times,
      L.limit.conjugate.variance t ≤ ENNReal.ofReal ((bamlerHn n : ℝ) * (0 - t))

/-- **Child: the one-point extension keeps future continuity** (generic). Let `P` over `I`
extend `Q` over `I₀` by a point at a time `a` after all times of `Q`: `P.times = {a} ∪ Q.times`,
a singleton slice at `a`, and an almost-always isometry from `Q` onto `P` restricted to `I₀`,
defined at every time of `Q`. If `Q.flow` is future continuous, so is `P.flow`.
*Why true:* at `a` the future of `a` is `{a}`, and a function on a one-point space is
continuous. At `t₀ ∈ Q.times`, `t₀ < a`, so `Iio a` is a neighbourhood of `t₀`: a conjugate
heat flow on `J ⊆ [t₀, ∞) ∩ P.times` restricts to `J ∩ Iio a ⊆ Q.times`, the isometry carries
it to a conjugate heat flow of `Q` with the same mean distances and variances, and the future
continuity of `Q` at `t₀` gives continuity on `J ∩ Iio a`, a neighbourhood of `t₀` in `J`.
*Estimate:* 150–250 lines. -/
def SingletonExtensionFutureContinuousStatement : Prop :=
  ∀ {I₀ I : Set ℝ} (Q : MetricFlowPair.{0} I₀) (P : MetricFlowPair.{0} I) (hI₀ : I₀ ⊆ I)
    (a : ℝ), (∀ t ∈ Q.times, t < a) → P.times = insert a Q.times → P.HasSingletonSlice a →
    (∃ φ : AEIsometry Q (P.restrict hI₀), φ.times = Q.times) →
    Q.flow.IsFutureContinuous → P.flow.IsFutureContinuous

/-- **OFF-ROUTE (2026-11-30):** conditional on time-shift stability for arbitrary `t' → 0`,
which Lemma 19.1 does not give; the bridge uses `RowBridgeTimeShiftLimitStatement` instead.

**Child: the slab pairs of the bridge rows converge to the extension** (Bamler III,
l.7393, with Bamler II, "𝔽-convergence implies convergence within a correspondence"). For row
points converging to `x_∞`, admissible bridge rows along `σ` with tolerances `→ 0`, and any
`H_n`-concentrated, future continuous `R` over `(-∞, 0]` with a singleton slice at `0` and
`R_{<0}` identified with `L.limit`, there are a subsequence `φ` and a complete separable
correspondence `C` in which the slab pairs converge to `R` on compacts (`J = ∅`).
*Why true:* `R` is, up to flow isometry, the extension `𝒳_0 = {x_max}` of `L.limit`. The slab
pairs are the time-shifts by `t'ᵢ → 0` of the kernel pairs `(g_i, ν_{x'ᵢ,t'ᵢ})`; on every compact
`I' ⊂ (-∞, 0)` they are `𝔽`-close to the kernel pairs (Lem 19.1, last display), which converge
within `L.C` to `(L.limit, μ_∞)` (`ConvergesToFinal`); transport `L.C` through the
identification. Near `0` the pole slices `δ_{x'ᵢ}` converge to `δ_{x_max}` (the variances
`Var(ν_{x'ᵢ,t'ᵢ;t}) ≤ H_n (t'ᵢ - t)` and `Var(μ_{∞,t}) ≤ H_n |t|` are small). Glue a point at
time `0` to the transported `L.C`.
*Caveat:* for arbitrary `t'ᵢ → 0` the `𝔽`-closeness of the shifted and unshifted kernel pairs
is not supplied by Lem 19.1 (see `RowBridgeClosed.lean`).
*Estimate:* well over 400 lines; to be split further. -/
def RowBridgeLimitConvergenceStatement (n : ℕ) [NeZero n] : Prop :=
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
      ∀ R : MetricFlowPair.{0} (Iic (0 : ℝ)), R.times = Iic 0 → R.flow.IsFutureContinuous →
        R.flow.IsHConcentrated (bamlerHn n) → R.HasSingletonSlice 0 →
        RowBridgeIdentification L R →
        ∃ (φ : ℕ → ℕ) (C : MetricFlow.Correspondence.{0, 0}
            (fun o => (limitRowFamily (L.bridgeRows Y σ t' x' ε hε hwin hent) φ R o).flow)
            (Iic (0 : ℝ))),
          StrictMono φ ∧ (∀ t, CompleteSpace (C.Space t)) ∧
            (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
            ConvergesWithinOnCompacts (limitRowFamily (L.bridgeRows Y σ t' x' ε hε hwin hent)
              φ R) C ∅

/-! ## The bounds of Definition 7.1 for a singleton terminal slice -/

/-- A pair with a singleton slice at `a` has, at time `a`, a Dirac distinguished probability,
which satisfies the bounds of Definition 7.1 with `V = 0`, `b = 1`, `r = 1`. -/
theorem hasVarianceMassBounds_of_hasSingletonSlice {I : Set ℝ} (R : MetricFlowPair.{0} I)
    {a : ℝ} (hs : R.HasSingletonSlice a) (s : ℝ) (hsa : s = a) (h : s ∈ R.times) :
    Compactness.HasVarianceMassBounds (R.conjugate.probability ⟨s, h⟩) 1 0 (fun _ => 1) := by
  subst hsa
  obtain ⟨_, hsub⟩ := hs
  have : Subsingleton (R.flow.Slice ⟨s, h⟩) := hsub
  obtain ⟨x⟩ := R.nonempty_slice ⟨s, h⟩
  have hμ : R.conjugate.probability ⟨s, h⟩ = diracProba x := by
    apply ProbabilityMeasure.toMeasure_injective
    ext S _
    rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp
    · have hS : S = univ := eq_univ_of_forall fun z => Subsingleton.elim y z ▸ hy
      subst hS
      rw [measure_univ, measure_univ]
  rw [hμ]
  exact Compactness.hasVarianceMassBounds_diracProba x zero_le_one (fun _ _ => le_rfl) 0

/-- **Definition 7.1 for a pair over `(-∞, 0]` with a singleton slice at `0`.** If
`R.times = (-∞, 0]`, `R` is `H`-concentrated and its slice at `0` is a point, then `R` satisfies
the bounds of Definition 7.1 with `V = 0`, `b = 1`, `r = 1` on every `J ⊆ (-∞, 0]`. -/
theorem compactnessBounds_of_singleton_zero (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
    (hR : R.times = Iic 0) {H : ℝ≥0} (hH : R.flow.IsHConcentrated H)
    (hs : R.HasSingletonSlice 0) (J : Set ℝ) (hJ : J ⊆ Iic 0) :
    R.CompactnessBounds J H 0 (fun _ => 1) 1 where
  fully := hJ.trans hR.ge
  concentrated := hH
  terminal := fun _ => hasVarianceMassBounds_of_hasSingletonSlice R hs _ csSup_Iic _
  left_limit := fun _ => by
    rw [csSup_Iic]
    refine R.conjugate.leftVarianceLimsup_le_of_variance_bound (H := H) fun t ht => ?_
    simpa using R.variance_le_of_hasSingletonSlice hH hs t ht.le

/-! ## The extension and the identification -/

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤)

/-- `(-∞, 0) ⊆ (-∞, 0]`. -/
theorem limitTimes_top_subset_Iic : limitTimes (⊤ : ℝ≥0∞) ⊆ Iic (0 : ℝ) :=
  fun _ ht => ht.1.le

/-- **The identification from an almost-always isometry.** If `R.times = {0} ∪ L.limit.times`
and an almost-always isometry from `L.limit` onto `R` restricted to `(-∞, 0)` is defined at
every time of `L`, then `R_{<0}` is identified with `L.limit`. -/
def rowBridgeIdentificationOfAEIsometry (R : MetricFlowPair.{0} (Iic (0 : ℝ)))
    (hR : R.times = insert 0 L.limit.times)
    (φ : AEIsometry L.limit (R.restrict limitTimes_top_subset_Iic))
    (hφ : L.limit.times ⊆ φ.times) : RowBridgeIdentification L R where
  subset := fun t ht => by
    rw [hR]
    exact Or.inr ht
  neg_mem := fun t ht h0 => by
    rw [hR] at ht
    exact ht.resolve_left h0.ne
  iso :=
    { slice := fun t => φ.symm.iso.slice ⟨t, hφ t.2⟩
      map_kernel := fun s t hst x => φ.symm.iso.map_kernel ⟨s, hφ s.2⟩ ⟨t, hφ t.2⟩ hst x }
  map_probability := fun t => φ.symm.map_probability ⟨t, hφ t.2⟩

/-- **The extension `𝒳_0 = {x_max}`, `ν_{x_max;t} = μ_{∞,t}`** (l.647–648; Bamler II,
Remark 5.9). Given `Var(μ_{∞,t}) ≤ H_n |t|` and the future continuity child, there is `R` over
`(-∞, 0]` with `R.times = (-∞, 0]`, future continuous, `H_n`-concentrated, with a singleton slice
at `0`, and `R_{<0}` identified with `L.limit`. -/
theorem exists_rowBridgeLimitExtension
    (hvar : ∀ t : L.limit.times,
      L.limit.conjugate.variance t ≤ ENNReal.ofReal ((bamlerHn n : ℝ) * (0 - t)))
    (hfc : SingletonExtensionFutureContinuousStatement) :
    ∃ R : MetricFlowPair.{0} (Iic (0 : ℝ)), R.times = Iic 0 ∧ R.flow.IsFutureContinuous ∧
      R.flow.IsHConcentrated (bamlerHn n) ∧ R.HasSingletonSlice 0 ∧
      Nonempty (RowBridgeIdentification L R) := by
  have hlt : ∀ t ∈ L.limit.times, t < 0 := fun t ht => (L.limit.subset ht).1
  have hI : Iic (0 : ℝ) ⊆ insert 0 (limitTimes ⊤) := fun t ht => by
    rcases (show t ≤ 0 from ht).lt_or_eq with h | h
    · exact Or.inr ⟨h, ENNReal.ofReal_lt_top⟩
    · exact Or.inl h
  obtain ⟨R, hR, hs, ⟨φ, hφ⟩, -, hc⟩ :=
    exists_singletonExtension L.limit 0 hlt limitTimes_top_subset_Iic hI (mem_Iic.2 le_rfl)
  refine ⟨R, ?_, hfc L.limit R limitTimes_top_subset_Iic 0 hlt hR hs ⟨φ, hφ⟩
    L.futureContinuous, (hc _).2 ⟨L.hConcentrated, hvar⟩, hs,
    ⟨L.rowBridgeIdentificationOfAEIsometry R hR φ hφ.ge⟩⟩
  rw [hR, L.times_eq, limitTimes_top, Iio_insert]

end NoncollapsedRFLimit

/-! ## The assembly -/

/-- **OFF-ROUTE (2026-11-30):** conditional on time-shift stability for arbitrary `t' → 0`,
which Lemma 19.1 does not give; the bridge uses `RowBridgeTimeShiftLimitStatement` instead.

**Child (b) of the row bridge, over its children**: the variance bound, the future
continuity of one-point extensions, and the convergence of the slab pairs. -/
theorem rowBridgeLimit_of_children {n : ℕ} [NeZero n] (hvar : RowBridgeLimitVarianceStatement n)
    (hfc : SingletonExtensionFutureContinuousStatement)
    (hconv : RowBridgeLimitConvergenceStatement n) : RowBridgeLimitStatement n := by
  intro Y₀ τ₀ L t' x' hfin Y σ ε hε hwin hent hσ hεt
  obtain ⟨R, hR, hfcR, hH, hs, ⟨ι⟩⟩ :=
    L.exists_rowBridgeLimitExtension (hvar Y₀ τ₀ L t' x' hfin) hfc
  obtain ⟨φ, C, hφ, hcomp, hsep, hC⟩ :=
    hconv Y₀ τ₀ L t' x' hfin Y σ ε hε hwin hent hσ hεt R hR hfcR hH hs ι
  refine ⟨φ, R, C, ⟨hφ, hR, hfcR, fun J hJ => ?_, hs, hcomp, hsep, hC⟩, ⟨ι⟩⟩
  rw [finrank_euclideanSpace_fin]
  exact compactnessBounds_of_singleton_zero R hR hH hs J hJ

end RicciFlow.Bamler.Structure

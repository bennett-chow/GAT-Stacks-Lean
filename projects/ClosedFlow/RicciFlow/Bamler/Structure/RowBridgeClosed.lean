/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowBridgeTimeShift
import RicciFlow.Bamler.Structure.RowBridgeEntropyRows

/-! # The row bridge over its remaining children (Bamler III, Lemma 19.1 and l.7393)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma 19.1 (l.7380–7391) and the reduction
paragraph l.7393. `NoncollapsedRFLimitRowBridgeStatement` with child (a) closed over
`RowBridgePoleNashStatement` (`rowBridgeTimeShift`) and child (e) closed unconditionally
(`rowBridgeEntropy_of_rows`):

* `noncollapsedRFLimitRowBridge_of_poleNash`: the bridge over `RowBridgePoleNashStatement` and
  the frozen child (b) `RowBridgeLimitStatement`.

## Child (b) is stronger than its proof

`RowBridgeLimitStatement` quantifies over every `(t', x')` with `L.ConvergesToFinal t' x'`. Its
docstring argument uses the last display of Lem 19.1: the slab pair of row `i` (times shifted by
`t'ᵢ`) is `𝔽`-close to the unshifted kernel pair `(g_i, ν_{x'ᵢ,t'ᵢ})`. That holds for the
times chosen in Lem 19.1, which are small relative to the time-modulus of row `i`; it does not
follow for arbitrary `t'ᵢ → 0`, where the statement needs `𝔽`-continuity of the limit pair
`(𝒳, μ_∞)` under small time translations, which neither the source nor the library provides.
No counterexample is known. The add-only sibling `RowBridgeTimeShiftLimitStatement` asks for
the limit only along some row points (those that Lem 19.1 chooses), and suffices for the bridge
(`noncollapsedRFLimitRowBridge_of_timeShiftLimit`); the frozen children imply it
(`rowBridgeTimeShiftLimit_of_children`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ENNReal

namespace RicciFlow.Bamler.Structure

/-- **The bridge over `RowBridgePoleNashStatement` and child (b)**: child (a) is
`rowBridgeTimeShift`, child (e) is `rowBridgeEntropy_of_rows`. -/
theorem noncollapsedRFLimitRowBridge_of_poleNash {n : ℕ} [NeZero n]
    (hpole : RowBridgePoleNashStatement) (hb : RowBridgeLimitStatement n) :
    NoncollapsedRFLimitRowBridgeStatement n :=
  noncollapsedRFLimitRowBridge_of_children (rowBridgeTimeShift hpole) rowBridgeEntropy_of_rows hb

/-- **(a + b) Some row points with a limit of the bridge rows** (add-only sibling of
`RowBridgeLimitStatement`, `T_∞ = ∞`; Bamler III, Lem 19.1 and l.7393). There are row points
`(x'ᵢ, t'ᵢ) → x_∞` within `L.C` such that for every admissible choice of bridge rows along a
subsequence `σ` with tolerances `→ 0` there are `φ`, `R` over `(-∞, 0]` and `C` with
`IsLimitRowSlabLimit` and `R_{<0}` identified with `L.limit`.
*Why true:* take `(x'ᵢ, t'ᵢ)` from the diagonal argument of Lem 19.1, with `t'ᵢ` so small that
the shifted row `(g_{i, · + t'ᵢ}, ν_{x'ᵢ,t'ᵢ; · + t'ᵢ})` is `𝔽`-close to `(g_i, ν_{x'ᵢ,t'ᵢ})` on
`[-i, -1/i]` within `1/i` (Lem 19.1, last display), and the kernels `W_1`-close to `μ_i`
(`rowBridgeTimeShift`). Then argue as in the docstring of `RowBridgeLimitStatement`: `R` is the
extension of `L.limit` by `𝒳_0 = {x_max}` (l.647–648) and the identification is the identity. -/
def RowBridgeTimeShiftLimitStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (L : NoncollapsedRFLimit n Y₀ τ₀ ⊤),
    ∃ (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
      (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
      L.ConvergesToFinal t' x' ∧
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

/-- The frozen children (a) and (b) imply the sibling. -/
theorem rowBridgeTimeShiftLimit_of_children {n : ℕ} [NeZero n]
    (ha : RowBridgeTimeShiftStatement n) (hb : RowBridgeLimitStatement n) :
    RowBridgeTimeShiftLimitStatement n := by
  intro Y₀ τ₀ L
  obtain ⟨t', x', hconv, -⟩ := ha Y₀ τ₀ ⊤ L
  exact ⟨t', x', hconv, hb Y₀ τ₀ L t' x' hconv⟩

/-- **The bridge over the sibling** (with child (e) `rowBridgeEntropy_of_rows`). -/
theorem noncollapsedRFLimitRowBridge_of_timeShiftLimit {n : ℕ} [NeZero n]
    (h : RowBridgeTimeShiftLimitStatement n) : NoncollapsedRFLimitRowBridgeStatement n := by
  intro Y₀ τ₀ L
  obtain ⟨t', x', hconv, hb⟩ := h Y₀ τ₀ L
  obtain ⟨Y, hY⟩ := rowBridgeEntropy_of_rows Y₀ τ₀ L t' x' hconv
  obtain ⟨σ, ε, hε, hwin, hent, hσ, hεt⟩ := L.exists_bridge_selection t' x' hconv.1 hY
  obtain ⟨φ, R, C, hZ, hι⟩ := hb Y σ ε hε hwin hent hσ hεt
  refine ⟨t', x', hconv, Y, σ, ε, hε, hwin, hent, hσ, hεt, φ, R, C, hZ, ?_, hι⟩
  intro a _
  have hlim : Tendsto (fun k => (L.bridgeRows Y σ t' x' ε hε hwin hent k).tolerance) atTop
      (𝓝 0) := hεt
  obtain ⟨N, hN⟩ := hZ.exists_setting_restrict hlim a
  exact ⟨N, hN N le_rfl⟩

end RicciFlow.Bamler.Structure

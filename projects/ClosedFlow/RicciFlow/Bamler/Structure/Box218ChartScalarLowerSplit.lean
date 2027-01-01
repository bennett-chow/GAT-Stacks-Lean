/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ChildLeavesProof
import RicciFlow.Bamler.Structure.Box210BoundsSmooth
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat

/-! # Box 2.18, `hnonneg` child 2: the chart scalar lower bound, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 2.18, l.7655 ("`R` is
bounded from below"), with Bamler I, `Lem_lower_scal`.

`Box218ChartScalarLowerStatement` (`Box218ChildLeavesProof.lean`, frozen) says that in every
regular chart `φ` of `𝒳_{<0}`, at a chart time `s` and for `-s < T`, `ofReal T < T_∞`,
`R_{φ.metric s} ≥ -n / (2 (s + T))`. It is split into three pieces:

* (L1) **the row bound**, proved: `box218_rowScalarLower` (one row with `T < Tᵢ`, the maximum
  principle on `[-T, s]`, `scalar_ge_of_past_room`) and `box218_eventually_rowScalarLower`
  (`Tᵢ → T_∞ > T`, so eventually every row);
* (L2) **the child** `Box218ChartScalarCaptureStatement`: at every point `(p, s)` of a regular
  chart of dimension `≥ 2`, the chart scalar curvature is a limit of row scalar curvatures at
  the same time `s`, along a subsequence;
* (L3) **the glue**, proved: `box218ChartScalarLower_of_capture`. Charts of dimension `≤ 1`
  have `R = 0 ≥ -n / (2 (s + T))`; otherwise (L1) passes to the limit along (L2).

`box218ScalarNonneg_of_scaledTransfer_capture` closes `Box218ScalarNonnegStatement` over the
scaled transfer child (child 1) and (L2).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## (L1) The row bound -/

/-- **(L1) The row bound** (Bamler I, `Lem_lower_scal`): on a row with `T < Tᵢ`, at a time
`s < 0` with `-s < T`, `R_{g_{i,s}} ≥ -n / (2 (s + T))` everywhere (the row is a Ricci flow of a
closed manifold on `[-T, s]`). -/
theorem box218_rowScalarLower {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) {s T : ℝ} (hs : s < 0) (hsT : -s < T)
    (hTi : ENNReal.ofReal T < L.toSmoothSeq.T i) (y : L.toSmoothSeq.M i) :
    -(n : ℝ) / (2 * (s + T)) ≤ metricScalarAt (L.g i s) y := by
  have hc : 0 < s + T := by linarith
  have hwin : Icc (-T) s ⊆ limitTimes (L.toSmoothSeq.T i) := fun r hr =>
    ⟨hr.2.trans_lt hs, (ENNReal.ofReal_le_ofReal (by linarith [hr.1])).trans_lt hTi⟩
  have h := scalar_ge_of_past_room (L.toSmoothSeq.isRicciFlowOn i) hc (a := -T) (s := s)
    (by linarith) hwin y
  rwa [finrank_euclideanSpace_fin] at h

/-- **(L1) eventually**: since `Tᵢ → T_∞` and `ofReal T < T_∞`, eventually every row satisfies
the bound of `box218_rowScalarLower` at time `s`. -/
theorem box218_eventually_rowScalarLower {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) {s T : ℝ} (hs : s < 0) (hsT : -s < T)
    (hT : ENNReal.ofReal T < Tinf) :
    ∀ᶠ i in atTop, ∀ y : L.toSmoothSeq.M i,
      -(n : ℝ) / (2 * (s + T)) ≤ metricScalarAt (L.g i s) y := by
  filter_upwards [L.T_tendsto.eventually (lt_mem_nhds hT)] with i hi y
  exact box218_rowScalarLower L i hs hsT hi y

/-! ## (L2) The child -/

/-- **Child (L2): scalar capture at regular chart points.** For every regular chart `φ` of
`𝒳_{<0}` of dimension `≥ 2`, every chart time `s` and every `p`, there are a subsequence `ψ` and
row points `xₖ ∈ M_{ψ k}` with `R_{g_{ψ k, s}}(xₖ) → R_{φ.metric s}(p)`.
*Source:* Bamler III, Theorem 2.5 (`Thm_R_RR_star_intro`, l.534, with Theorem 2.14 for this
setting): `ℛ = ℛ*`; Bamler II, Theorem 9.31: smooth convergence on `ℛ*`.
*Why true:* `φ(p, s)` lies in `ℛ = ℛ*`. By Theorem 9.31 there are time-preserving
diffeomorphisms `ψᵢ` from an exhaustion of `ℛ` onto open subsets of the row spacetimes with
`ψᵢ^* gᵢ → g` in `C^∞_loc`; `φ.metric` is the metric of `ℛ` read in the chart (compatibility
of the atlas), so with `xᵢ` the spatial part of `ψᵢ(φ(p, s))` (at time `s`), the 2-jets of the
metric coefficients converge at `p` and the scalar curvatures converge (as in
`SliceConvergence.tendsto_metricScalarAt_ratio` for `LimitRow`). A nonempty chart has dimension
`n` (`ℛ*` is locally a smooth limit of `n`-manifolds); an empty chart makes the statement
vacuous. Charts of dimension `≤ 1` are excluded only because the glue does not need them.
*Size:* 300-600 lines: a `NoncollapsedRFLimit` slice engine (`ℛ ⊆ ℛ*` through Theorem 2.5,
then a `SliceConvergence` analogue at time `s` for the rows over `(-Tᵢ, 0)`) plus the scalar
convergence along it (reusing `tendsto_metricScalarAt_ratio`). -/
def Box218ChartScalarCaptureStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas, 2 ≤ φ.dim → ∀ (s : φ.times) (p : φ.Carrier),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ x : ∀ k, L.toSmoothSeq.M (ψ k),
        Tendsto (fun k => metricScalarAt (L.g (ψ k) s) (x k)) atTop
          (𝓝 (metricScalarAt (φ.metric s) p))

/-! ## (L3) The glue -/

/-- **`Box218ChartScalarLowerStatement` over the scalar capture (L2).** Charts of dimension
`≤ 1` are flat; otherwise the eventual row bound (L1) passes to the limit. -/
theorem box218ChartScalarLower_of_capture (hcap : Box218ChartScalarCaptureStatement) :
    Box218ChartScalarLowerStatement := by
  intro n _ Y₀ τ₀ Tinf L φ hφ s T hsT hT p
  have hs0 : (s : ℝ) < 0 := (L.limit.subset (φ.times_subset s.2)).1
  by_cases hd : 2 ≤ φ.dim
  · obtain ⟨ψ, hψ, x, hx⟩ := hcap L φ hφ hd s p
    have hev := hψ.tendsto_atTop.eventually (box218_eventually_rowScalarLower L hs0 hsT hT)
    exact ge_of_tendsto hx (hev.mono fun k hk => hk (x k))
  · have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)) ≤ 1 := by
      rw [finrank_euclideanSpace_fin]
      omega
    rw [metricScalarAt_eq_zero_of_finrank_le_one (φ.metric s) h1 p]
    have hpos : 0 < (s : ℝ) + T := by linarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- **`Box218ScalarNonnegStatement` (`R_X ≥ 0`, l.7655) over the scaled transfer (child 1) and
the scalar capture (L2).** -/
theorem box218ScalarNonneg_of_scaledTransfer_capture
    (htr : Box218ScalarScaledTransferStatement) (hcap : Box218ChartScalarCaptureStatement) :
    Box218ScalarNonnegStatement :=
  box218ScalarNonneg_of_children htr (box218ChartScalarLower_of_capture hcap)

end RicciFlow.Bamler.Structure

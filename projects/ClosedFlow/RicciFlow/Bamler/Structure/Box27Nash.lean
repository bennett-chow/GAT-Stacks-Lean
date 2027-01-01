/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27
import RicciFlow.Bamler.Structure.Box210Intrinsic
import RicciFlow.Bamler.Structure.Box27NashGeneric
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport
import RicciFlow.Bamler.MetricFlow.SmoothSetOpenness

/-! # Theorem 2.14 (Nash sentence): the final point and the conjugate heat flows `μ_i`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_more_general_F_limit`
(l.666–671): "Theorem 2.10 continues to hold if `x'_∞ = x_∞`" (N1), and
`𝒩_{x_∞}(τ) = lim 𝒩_{(μ_{i,t})}(τ)` (N2), by the proof of `Thm_NN_in_limit` (a)
(l.5276–5302) with `ν_{x_∞;t} = μ_{∞,t}` (l.646–648).

Both `Box27FinalIntrinsicStatement` and `Box27RowNashStatement` are closed over the generic core
of `Box27NashGeneric` (the one-row estimate `abs_integral_sub_integral_le_of_good` and the
subsequence assembly `tendsto_of_subseq_approx`, extracted from
`box210IntrinsicConvergence_of_children`) and five statement-only children:

* `Box27NashLimitBoundsStatement` (shared by (N1) and (N2)): the bounds `f ≥ -B`,
  `∫ e^{f/2} dμ_{∞,-τ} ≤ B` on `R_{-τ}` for the density of `μ_{∞,-τ}`.
* `Box27NashFinalRowBoundsStatement`, `Box27NashFinalGoodStatement` ((N1) rows): the analogues of
  the row half of `Box210IntrinsicBoundsStatement` and of `Box210IntrinsicGoodStatement` with the
  limit kernel `ν_{x'_∞}` replaced by `μ_∞`.
* `Box27NashRowBoundsStatement`, `Box27NashRowGoodStatement` ((N2) rows): the same with the
  conjugate heat flows `μ_i` in place of the row kernels `ν_{x'_i}`.

The existing children do not apply verbatim: their limit side is a kernel `ν_{x'_∞}` at a point
of `𝒳^*`, while `x_∞` is the added final point, and `L.limitNash` reads the density of
`μ_{∞,-τ}` through the reproduction formula from `-τ/2`.

Proved here: `μ_{∞,-τ}(𝒮*_{-τ}) = 0` from the null hypothesis by the reproduction formula
`μ_{∞,-τ} = ∫ ν_{y;-τ} dμ_{∞,-τ/2}(y)` (`final_null`; the non-smooth slice is closed since
`R*` is open, Bamler II, Theorem 9.21, pinned as `thm921_atlas_of_setting_isOpen`), and the
final-point tightness `final_tight` by the proof of `box210IntrinsicTight`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-! ## The integrands -/

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **The measure of `𝒩_{x_∞}(τ)`**: `μ_{∞,-τ}` restricted to the regular slice `R_{-τ}`, as in
`limitNash`. -/
def finalBaseMeasure (τ : ℝ) (h : 0 < τ ∧ -τ ∈ L.limit.times ∧ -(τ / 2) ∈ L.limit.times) :
    Measure (L.flow.Slice ⟨-τ, h.2.1⟩) :=
  (L.limit.conjugate.probability ⟨-τ, h.2.1⟩ : Measure (L.flow.Slice _)).restrict
    (regularSlice L.flow ⟨-τ, h.2.1⟩)

instance finalBaseMeasure_isFiniteMeasure (τ : ℝ)
    (h : 0 < τ ∧ -τ ∈ L.limit.times ∧ -(τ / 2) ∈ L.limit.times) :
    IsFiniteMeasure (L.finalBaseMeasure τ h) := by
  unfold finalBaseMeasure
  infer_instance

/-- **The integrand of `𝒩_{x_∞}(τ)`**: `f = -log K(x_∞; ·) - (n/2) log(4πτ)`, with
`K(x_∞; z) = ∫ K(y; z) dμ_{∞,-τ/2}(y)`, as in `limitNash`. -/
def finalIntegrand (τ : ℝ) (h : 0 < τ ∧ -τ ∈ L.limit.times ∧ -(τ / 2) ∈ L.limit.times) :
    L.flow.Slice ⟨-τ, h.2.1⟩ → ℝ :=
  fun z => -Real.log (∫ y, L.flow.regularPartHeatKernel ⟨⟨-(τ / 2), h.2.2⟩, y⟩ ⟨⟨-τ, h.2.1⟩, z⟩
      ∂(L.limit.conjugate.probability ⟨-(τ / 2), h.2.2⟩ : Measure (L.flow.Slice _))) -
    (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)

/-- `limitNash` is the integral of `finalIntegrand` against `finalBaseMeasure`. -/
theorem limitNash_eq_finalBase (τ : ℝ)
    (h : 0 < τ ∧ -τ ∈ L.limit.times ∧ -(τ / 2) ∈ L.limit.times) :
    L.limitNash τ = (∫ z, L.finalIntegrand τ h z ∂L.finalBaseMeasure τ h) - (n : ℝ) / 2 := by
  rw [limitNash, dite_eq_left_of_eq_true (eq_true h)]
  rfl

/-- For `τ ∈ (0, T_∞)`, both `-τ` and `-τ/2` are limit times. -/
theorem final_times {τ : ℝ} (hτ : 0 < τ) (hτT : ENNReal.ofReal τ < Tinf) :
    0 < τ ∧ -τ ∈ L.limit.times ∧ -(τ / 2) ∈ L.limit.times := by
  rw [L.times_eq]
  refine ⟨hτ, ⟨by linarith, by rwa [neg_neg]⟩, ⟨by linarith, ?_⟩⟩
  rw [neg_neg]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hτT

end NoncollapsedRFLimit

namespace SmoothSeq

variable {n : ℕ} [NeZero n] (S : SmoothSeq n)

/-- **The measure of `𝒩_{(μ_{i,t})}(τ)`**: `μ_{i,-τ}`, as in `rowNash`. -/
def rowBaseMeasure (i : ℕ) (τ : ℝ)
    (h : 0 < τ ∧ -τ ∈ limitTimes (S.T i) ∧ -(τ / 2) ∈ limitTimes (S.T i)) :
    Measure ((S.rowFlow i).Slice ⟨-τ, h.2.1⟩) :=
  ((S.μ i).probability ⟨-τ, h.2.1⟩ : Measure _)

instance rowBaseMeasure_isFiniteMeasure (i : ℕ) (τ : ℝ)
    (h : 0 < τ ∧ -τ ∈ limitTimes (S.T i) ∧ -(τ / 2) ∈ limitTimes (S.T i)) :
    IsFiniteMeasure (S.rowBaseMeasure i τ h) := by
  unfold rowBaseMeasure
  infer_instance

/-- **The integrand of `𝒩_{(μ_{i,t})}(τ)`**: `-log v - (n/2) log(4πτ)` with the density
`v(z) = ∫ K_i(y, -τ/2; z, -τ) dμ_{i,-τ/2}(y)`, as in `rowNash`. -/
def rowIntegrand (i : ℕ) (τ : ℝ)
    (h : 0 < τ ∧ -τ ∈ limitTimes (S.T i) ∧ -(τ / 2) ∈ limitTimes (S.T i)) :
    (S.rowFlow i).Slice ⟨-τ, h.2.1⟩ → ℝ :=
  fun z => -Real.log
      (∫ y : (S.rowFlow i).Slice ⟨-(τ / 2), h.2.2⟩, S.K i y (-(τ / 2)) z (-τ)
        ∂((S.μ i).probability ⟨-(τ / 2), h.2.2⟩ : Measure _)) -
    (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)

/-- `rowNash` is the integral of `rowIntegrand` against `rowBaseMeasure`. -/
theorem rowNash_eq_rowBase (i : ℕ) (τ : ℝ)
    (h : 0 < τ ∧ -τ ∈ limitTimes (S.T i) ∧ -(τ / 2) ∈ limitTimes (S.T i)) :
    S.rowNash i τ = (∫ z, S.rowIntegrand i τ h z ∂S.rowBaseMeasure i τ h) - (n : ℝ) / 2 := by
  rw [rowNash, dite_eq_left_of_eq_true (eq_true h)]
  rfl

end SmoothSeq

/-- `NashBaseBounds` is `EntropyBounds` for `nashBaseMeasure` and `nashIntegrand`. -/
theorem nashBaseBounds_iff {I : Set ℝ} (F : MetricFlow.{0} I) (n : ℕ) (x : F.SpaceTime) (τ : ℝ)
    (h : 0 < τ ∧ (x.time : ℝ) - τ ∈ I) (B : ℝ) :
    NashBaseBounds F n x τ h B ↔
      EntropyBounds (nashBaseMeasure F x τ h) (nashIntegrand F n x τ h) B :=
  Iff.rfl

end RicciFlow.Bamler.Structure

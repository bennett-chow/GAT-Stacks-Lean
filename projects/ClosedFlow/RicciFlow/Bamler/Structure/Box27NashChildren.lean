/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27NashNull

/-! # Theorem 2.14 (Nash sentence), (N1) and (N2), closed over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_more_general_F_limit`
(l.666–671), by the proof of `Thm_NN_in_limit` (a) (l.5276–5302) with `ν_{x_∞;t} = μ_{∞,t}`
(l.646–648).

* `box27FinalIntrinsic_of_children`: `Box27FinalIntrinsicStatement` over
  `Box27NashLimitBoundsStatement`, `Box27NashFinalRowBoundsStatement` and
  `Box27NashFinalGoodStatement`.
* `box27RowNash_of_children`: `Box27RowNashStatement` over `Box27NashLimitBoundsStatement`,
  `Box27NashRowBoundsStatement` and `Box27NashRowGoodStatement`.

The limit side (`finalBaseMeasure`, `finalIntegrand`, the bound child, `final_tight`) is shared;
the two row sides differ in their measures (`ν_{x'_i;t'_i - τ}` on the row pair against
`μ_{i,-τ}` on the row flow) and integrands (the kernel `K(x'_i; ·)` against the reproduction
density of `μ_{i,-τ}`). Both assemblies are the generic `abs_integral_sub_integral_le_of_good`
and `tendsto_of_subseq_approx`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Child (the bounds at the final point)** (Bamler III, l.5283–5291 and
(`eq_fxpinfty_bounds`) at `x'_∞ = x_∞`, l.669–670). For `τ ∈ (0, T_∞)`, under the null
condition, the integrand `f` of `𝒩_{x_∞}(τ)` (`dμ_{∞,-τ} = (4πτ)^{-n/2} e^{-f} dg` on `R_{-τ}`,
the density read by reproduction from `-τ/2`) has `f ≥ -B` a.e. and `∫_{R_{-τ}} e^{f/2} dμ_{∞,-τ}
≤ B` (that is, `∫ e^{-f/2} dg ≤ (4πτ)^{n/2} B`).

*Why true.* On the rows, (2.13) with `Prop_NN_variation_bound` and the monotonicity of the
pointed Nash entropy bound `𝒩` below at the points `(y_j, t'_j) → μ_i` of l.664–665, so
`Prop_L_infty_HK_bound` bounds the density of `μ_{i,-τ}` by `C τ^{-n/2}` and `Prop_int_ealphaf`
gives `∫ e^{-f_i/2} dg_{i,-τ} ≤ C`. Both pass to the smooth limit on `R*_{-τ}` (Bamler II,
Theorem 9.21), and `R_{-τ} ∖ R*_{-τ}` is `μ_{∞,-τ}`-null (`final_null`); on `R` the reproduction
integral is the density of `μ_{∞,-τ}`, since `μ_{∞,-τ/2}` charges no singular point. -/
def Box27NashLimitBoundsStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial),
    (∀ (t : L.limit.times) (x : L.flow.Slice t) (s : ℝ) (hs : s ∈ L.limit.times)
      (hst : s < (t : ℝ)),
      L.flow.kernel ⟨s, hs⟩ t hst.le x
        {y | (⟨⟨s, hs⟩, y⟩ : L.flow.SpaceTime) ∉
          smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0) →
    ∀ (τ : ℝ) (h : 0 < τ ∧ -τ ∈ L.limit.times ∧ -(τ / 2) ∈ L.limit.times),
      ∃ B : ℝ, 0 ≤ B ∧ EntropyBounds (L.finalBaseMeasure τ h) (L.finalIntegrand τ h) B

/-- **Child ((N1) rows: the bounds)** (Bamler III, l.5283–5291 with `x'_∞ = x_∞`). If the row
points `(x'_i, t'_i)` converge to `x_∞` within `L.C` and `τ ∈ (0, T_∞)`, there is one `B ≥ 0`
with `NashBaseBounds` for `ν_{x'_i; t'_i - τ}` for all large `i`.

*Why true.* The row half of `Box210IntrinsicBoundsStatement`: `ν_{x'_i}` is `W_1`-close to
`μ_i` at times `t ≤ -τ/2` for large `i` (the convergence to `μ_∞`), so (2.13) and
`Prop_NN_variation_bound` give `𝒩_{x'_i,t'_i}(τ) ≥ -C`; then `Prop_L_infty_HK_bound` gives
`f ≥ -C` and `Prop_int_ealphaf` gives `∫ e^{-f/2} dg ≤ C`, and on the rows the regular slice is
all of `M_i`. -/
def Box27NashFinalRowBoundsStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)), L.ConvergesToFinal t' x' →
    ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ∀ hi : 0 < τ ∧
          ((t' i : ℝ) - τ ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some i)).times),
        NashBaseBounds (pairFamily L.toSmoothSeq Tinf L.limit (some i)).flow n
          ⟨t' i, x' i⟩ τ hi B

/-- **Child ((N1) rows: smooth convergence on compacts of `R*`)** (Bamler III, l.5293–5302 with
`x'_∞ = x_∞`; Bamler II, Theorem 9.21 (f)). If `(x'_i, t'_i) → x_∞` within `L.C`, then along a
further subsequence `σ ∘ ns` of every subsequence `σ`: for every compact
`G ⊆ R_{-τ} ∩ R*_{-τ}` and `ε > 0`, for large `k` there is a measurable `G_k` in the row slice at
`t'_k - τ` with `ν_k(R_k ∖ G_k) ≤ μ_{∞,-τ}(R_{-τ} ∖ G) + ε` and the integrals of the entropy
integrands over `G_k` and `G` within `ε`.

*Why true.* `Box210IntrinsicGoodStatement` with `ν_{x'_∞}` replaced by `μ_∞`: the kernels
`ν_{x'_k}` converge within `L.C` to `μ_∞` on compact windows (`ConvergesToFinal`), and
`t'_k - τ → -τ`; by Theorem 9.21 (f) their densities converge smoothly near `G` through the maps
`ψ_k` to the density of `μ_{∞,-τ}`, which on `R` is the reproduction integral of
`finalIntegrand`. Take `G_k = ψ_k(G)`. On the rows `ν_k(R_k) = 1` and `μ_{∞,-τ}(R_{-τ}) = 1` by
`final_null`, so `ν_k(R_k ∖ G_k) = 1 - ν_k(G_k) → μ_{∞,-τ}(R_{-τ} ∖ G)`. -/
def Box27NashFinalGoodStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial),
    (∀ (t : L.limit.times) (x : L.flow.Slice t) (s : ℝ) (hs : s ∈ L.limit.times)
      (hst : s < (t : ℝ)),
      L.flow.kernel ⟨s, hs⟩ t hst.le x
        {y | (⟨⟨s, hs⟩, y⟩ : L.flow.SpaceTime) ∉
          smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0) →
    ∀ (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
      (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)), L.ConvergesToFinal t' x' →
    ∀ (τ : ℝ) (h : 0 < τ ∧ -τ ∈ L.limit.times ∧ -(τ / 2) ∈ L.limit.times),
      ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ G : Set (L.flow.Slice ⟨-τ, h.2.1⟩), IsCompact G →
          G ⊆ regularSlice L.flow ⟨-τ, h.2.1⟩ →
          (∀ y ∈ G, (⟨⟨-τ, h.2.1⟩, y⟩ : L.flow.SpaceTime) ∈
            smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible') →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ hk : 0 < τ ∧ ((t' (σ (ns k)) : ℝ) - τ ∈
              (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).times),
            ∃ Gk : Set ((pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow.Slice
                ⟨_, hk.2⟩),
              MeasurableSet Gk ∧
              nashBaseMeasure (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow
                  ⟨t' (σ (ns k)), x' (σ (ns k))⟩ τ hk Gkᶜ ≤
                L.finalBaseMeasure τ h Gᶜ + ENNReal.ofReal ε ∧
              |(∫ y in Gk, nashIntegrand
                    (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow n
                    ⟨t' (σ (ns k)), x' (σ (ns k))⟩ τ hk y
                  ∂nashBaseMeasure (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow
                    ⟨t' (σ (ns k)), x' (σ (ns k))⟩ τ hk) -
                ∫ z in G, L.finalIntegrand τ h z ∂L.finalBaseMeasure τ h| ≤ ε

/-- **Child ((N2) rows: the bounds)** (Bamler III, l.670–671 and l.5283–5291 with `μ_i` in place
of `ν_{x'_i}`). For `τ ∈ (0, T_∞)` there is one `B ≥ 0` such that for all large `i` the
integrand of `𝒩_{(μ_{i,t})}(τ)` satisfies `EntropyBounds` against `μ_{i,-τ}`.

*Why true.* (2.13) at `τ_0` and the monotonicity and variation bound of the Nash entropy give
`𝒩_{y_j,t'_j}(τ + t'_j) ≥ -C` along the points `(y_j, t'_j)` of l.664–665 with
`ν_{y_j,t'_j} → μ_i`; `Prop_L_infty_HK_bound` and `Prop_int_ealphaf` bound their densities and
`∫ e^{-f/2} dg` at `-τ` uniformly, and both bounds pass to `μ_{i,-τ}`, whose density is the
reproduction integral `∫ K_i(y, -τ/2; ·, -τ) dμ_{i,-τ/2}(y)`. For large `i`, `T_i > τ`. -/
def Box27NashRowBoundsStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ∀ hi : 0 < τ ∧ -τ ∈ limitTimes (L.toSmoothSeq.T i) ∧
          -(τ / 2) ∈ limitTimes (L.toSmoothSeq.T i),
        EntropyBounds (L.toSmoothSeq.rowBaseMeasure i τ hi) (L.toSmoothSeq.rowIntegrand i τ hi) B

/-- **Child ((N2) rows: smooth convergence on compacts of `R*`)** (Bamler III, l.670–671 and
l.5293–5302 with `μ_i` in place of `ν_{x'_i}`; Bamler II, Theorem 9.21 (f)). Along a further
subsequence `σ ∘ ns` of every subsequence `σ`: for every compact `G ⊆ R_{-τ} ∩ R*_{-τ}` and
`ε > 0`, for large `k` there is a measurable `G_k ⊆ M_{σ(ns k)}` with
`μ_{k,-τ}(G_kᶜ) ≤ μ_{∞,-τ}(R_{-τ} ∖ G) + ε` and the integrals of the entropy integrands over
`G_k` and `G` within `ε`.

*Why true.* The pairs `(M_i, μ_i)` converge within `L.C` to `(𝒳^*, μ_∞)` on compact windows
(the field `L.converges`); by Theorem 9.21 (f) the densities of `μ_{k,-τ}` and the metrics
converge smoothly near `G` through `ψ_k`. Take `G_k = ψ_k(G)`; `μ_{k,-τ}(M_k) = 1` and
`μ_{∞,-τ}(R_{-τ}) = 1` by `final_null`, so `μ_{k,-τ}(G_kᶜ) → μ_{∞,-τ}(R_{-τ} ∖ G)`. -/
def Box27NashRowGoodStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial),
    (∀ (t : L.limit.times) (x : L.flow.Slice t) (s : ℝ) (hs : s ∈ L.limit.times)
      (hst : s < (t : ℝ)),
      L.flow.kernel ⟨s, hs⟩ t hst.le x
        {y | (⟨⟨s, hs⟩, y⟩ : L.flow.SpaceTime) ∉
          smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0) →
    ∀ (τ : ℝ) (h : 0 < τ ∧ -τ ∈ L.limit.times ∧ -(τ / 2) ∈ L.limit.times),
      ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ G : Set (L.flow.Slice ⟨-τ, h.2.1⟩), IsCompact G →
          G ⊆ regularSlice L.flow ⟨-τ, h.2.1⟩ →
          (∀ y ∈ G, (⟨⟨-τ, h.2.1⟩, y⟩ : L.flow.SpaceTime) ∈
            smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible') →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ hk : 0 < τ ∧
              -τ ∈ limitTimes (L.toSmoothSeq.T (σ (ns k))) ∧
              -(τ / 2) ∈ limitTimes (L.toSmoothSeq.T (σ (ns k))),
            ∃ Gk : Set ((L.toSmoothSeq.rowFlow (σ (ns k))).Slice ⟨-τ, hk.2.1⟩),
              MeasurableSet Gk ∧
              L.toSmoothSeq.rowBaseMeasure (σ (ns k)) τ hk Gkᶜ ≤
                L.finalBaseMeasure τ h Gᶜ + ENNReal.ofReal ε ∧
              |(∫ z in Gk, L.toSmoothSeq.rowIntegrand (σ (ns k)) τ hk z
                  ∂L.toSmoothSeq.rowBaseMeasure (σ (ns k)) τ hk) -
                ∫ z in G, L.finalIntegrand τ h z ∂L.finalBaseMeasure τ h| ≤ ε

/-- Eventually `-τ` and `-τ/2` are row times, when `τ ∈ (0, T_∞)`. -/
theorem NoncollapsedRFLimit.eventually_row_nash_times {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) {τ : ℝ} (hτ : 0 < τ)
    (hτT : ENNReal.ofReal τ < Tinf) :
    ∀ᶠ i in atTop, 0 < τ ∧ -τ ∈ limitTimes (L.toSmoothSeq.T i) ∧
      -(τ / 2) ∈ limitTimes (L.toSmoothSeq.T i) := by
  filter_upwards [L.T_tendsto.eventually (lt_mem_nhds hτT)] with i hi
  refine ⟨hτ, ⟨by linarith, by rwa [neg_neg]⟩, ⟨by linarith, ?_⟩⟩
  rw [neg_neg]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hi

/-- **(N1): Theorem 2.10 at the final point, intrinsic form, closed over its children.** -/
theorem box27FinalIntrinsic_of_children (hlb : Box27NashLimitBoundsStatement)
    (hrb : Box27NashFinalRowBoundsStatement) (hgood : Box27NashFinalGoodStatement) :
    Box27FinalIntrinsicStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn hnull t' x' hc τ hτ hτT
  have h := L.final_times hτ hτT
  obtain ⟨B₁, hB₁, hl⟩ := hlb L hS hIn hnull τ h
  obtain ⟨B₂, -, hr⟩ := hrb L t' x' hc τ hτ hτT
  have hB : 0 ≤ max B₁ B₂ := le_max_of_le_left hB₁
  have hev := L.eventually_final_row_times hc.1 hτ hτT
  rw [L.limitNash_eq_finalBase τ h]
  refine tendsto_of_subseq_approx hB fun σ hσ => ?_
  obtain ⟨ns, hns, hG⟩ := hgood L hS hIn hnull t' x' hc τ h σ hσ
  refine ⟨ns, hns, fun η hη ε hε => ?_⟩
  obtain ⟨G, hGc, hGR, hGs, hGm⟩ := L.final_tight hS hIn hnull τ h ε hε
  have hsub : Tendsto (fun k => σ (ns k)) atTop atTop := (hσ.comp hns).tendsto_atTop
  filter_upwards [hsub.eventually hr, hsub.eventually hev, hG G hGc hGR hGs ε hε]
    with k hkb hke hkg
  have hk : 0 < τ ∧ ((t' (σ (ns k)) : ℝ) - τ ∈
      (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).times) := ⟨hτ, hke.1⟩
  obtain ⟨Gk, hGkm, hGkμ, hGkI⟩ := hkg hk
  have := nashBaseMeasure_isFiniteMeasure
    (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow
    ⟨t' (σ (ns k)), x' (σ (ns k))⟩ τ hk
  change |limitPointedNash (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow
      n ⟨t' (σ (ns k)), x' (σ (ns k))⟩ τ - _| ≤ _
  rw [limitPointedNash_eq_nashBase _ _ _ _ hk, sub_sub_sub_cancel_right]
  exact abs_integral_sub_integral_le_of_good hB hη hε
    (((nashBaseBounds_iff _ _ _ _ _ _).1 (hkb hk)).mono (le_max_right _ _))
    (hl.mono (le_max_left _ _)) hGc.isClosed.measurableSet hGkm hGm hGkμ hGkI

/-- **(N2): the Nash entropies of the conjugate heat flows of the rows converge, closed over
its children.** -/
theorem box27RowNash_of_children (hlb : Box27NashLimitBoundsStatement)
    (hrb : Box27NashRowBoundsStatement) (hgood : Box27NashRowGoodStatement) :
    Box27RowNashStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn hnull τ hτ hτT
  have h := L.final_times hτ hτT
  obtain ⟨B₁, hB₁, hl⟩ := hlb L hS hIn hnull τ h
  obtain ⟨B₂, -, hr⟩ := hrb L τ hτ hτT
  have hB : 0 ≤ max B₁ B₂ := le_max_of_le_left hB₁
  have hev := L.eventually_row_nash_times hτ hτT
  rw [L.limitNash_eq_finalBase τ h]
  refine tendsto_of_subseq_approx hB fun σ hσ => ?_
  obtain ⟨ns, hns, hG⟩ := hgood L hS hIn hnull τ h σ hσ
  refine ⟨ns, hns, fun η hη ε hε => ?_⟩
  obtain ⟨G, hGc, hGR, hGs, hGm⟩ := L.final_tight hS hIn hnull τ h ε hε
  have hsub : Tendsto (fun k => σ (ns k)) atTop atTop := (hσ.comp hns).tendsto_atTop
  filter_upwards [hsub.eventually hr, hsub.eventually hev, hG G hGc hGR hGs ε hε]
    with k hkb hk hkg
  obtain ⟨Gk, hGkm, hGkμ, hGkI⟩ := hkg hk
  rw [L.toSmoothSeq.rowNash_eq_rowBase _ _ hk, sub_sub_sub_cancel_right]
  exact abs_integral_sub_integral_le_of_good hB hη hε ((hkb hk).mono (le_max_right _ _))
    (hl.mono (le_max_left _ _)) hGc.isClosed.measurableSet hGkm hGm hGkμ hGkI

end RicciFlow.Bamler.Structure

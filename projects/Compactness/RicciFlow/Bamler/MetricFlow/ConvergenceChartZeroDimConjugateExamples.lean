/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartZeroDimConjugate
import RicciFlow.Bamler.MetricFlow.LimitMapConjugateFieldZeroDimExamples
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationSmoothExamples
import RicciFlow.Bamler.MetricFlow.Lemma923ChartConverges
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity

/-!
# Examples: Theorem 9.21(f) for `φ_∞` in dimension `0` (A0d's `hf`)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Theorem 9.21(f) for the chart `φ_∞` of the proof of Lemma 9.23 (F0's `ConjugateTendsto`; the
density line of Claim 9.23.4(a) and Definition 9.11(5)). Non-vacuity of
`ConvergenceChartZeroDimConjugate` (lane S7, part (b)).

* `pointRealization_conjugateTendsto`: A0d's `hf` for the `0`-dimensional `pointRealization`, for
  every limit map and every kernel extension with `HeatField` and `ConjugateField`.
* `pointRealization_exists_convergenceChart_unconditional`: the atlas member of
  `ConvergenceChartAdapterExamples.pointRealization_exists_convergenceChart` with its premise
  `hf` discharged; every hypothesis of A0d is proved, `ConjugateField` by lane S7 (a).
* `pointRealization_nonterminalDensity_tendsto`: the closed dimension-`0` instance of the density
  line of Theorem 9.21(a) with `Setting` (R-A0E's `point_nonterminalDensity_tendsto` without its
  premise `hf`): the supplier's densities converge on `interior φ_∞.times`.
* Air's call: with the chart dimension `n` a section variable, the hereditary Theorem 9.21(f) for a
  chart realization follows by `rcases Nat.eq_zero_or_pos n with h0 | hn` (passing `h0`) or by
  `obtain rfl | hn := Nat.eq_zero_or_pos n` (passing `rfl`); the branch `n > 0` is lane L7F's,
  taken here as a hypothesis.

In dimension `0` the densities are pinned exactly (`stage_density_eq_of_isChartDensityBefore`), so
these examples show that the hypotheses are jointly satisfiable; the convergence is eventual
equality.
-/

open Set Filter
open DifferentialGeometry RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

section Point

variable {Φ : LimitMap pointRealization} {Cs : ℝ}

/-- **A0d's `hf` for `pointRealization`** (Theorem 9.21(f) for `φ_∞`, Definitions 6.7/6.10 through
F0's `ConjugateTendsto`; domain below `T none` and inside `interior φ_∞.times`): for every kernel
extension `X` of every limit map with `HeatField` and `ConjugateField`, and every subsequence `κ`,
the stage densities read through the stage maps converge to the limit density
(`conjugateTendsto_toRegularChart_zero` with `n = 0` by `rfl` and `pointRealization_isSmooth`). -/
theorem pointRealization_conjugateTendsto (X : KernelExtension Φ Cs) (hheat : X.HeatField)
    (hconj : X.ConjugateField) :
    ∀ κ : ℕ → ℕ, StrictMono κ →
      ConjugateTendsto (fun _ : Option ℕ => pointPair)
        ((pointCorrespondence.reindex (Option.map (pointRealization.idx ∘ Φ.d))).reindex
          (Option.map κ))
        (X.toRegularChart hheat hconj) (fun k => pointRealization.chart (Φ.d (κ k)))
        (fun k => X.stageMap hheat hconj (κ k)) :=
  X.conjugateTendsto_toRegularChart_zero rfl hheat hconj pointRealization_isSmooth

/-- **The atlas member of Theorem 9.21 for `pointRealization`, unconditionally**: there are limit
maps and an extension of them, with `HeatField` (`pointRealization_heatField`) and
`ConjugateField` (Claim 9.23.8(a), `pointRealization_conjugateField_of_heatField`, lane S7 (a))
proved, and an atlas member of the data reindexed along `idx ∘ d` with limit chart `φ_∞` and
stage charts `pointRealization.chart ∘ d`. This is
`ConvergenceChartAdapterExamples.pointRealization_exists_convergenceChart` with its premise
(Theorem 9.21(f), A0d's `hf`) discharged by `conjugateTendsto_toRegularChart_zero`. -/
theorem pointRealization_exists_convergenceChart_unconditional :
    ∃ Φ : LimitMap pointRealization, ∃ Cs : ℝ, ∃ X : KernelExtension Φ Cs,
      ∃ hheat : X.HeatField, ∃ hconj : X.ConjugateField,
        ∃ K : ConvergenceChart (fun _ : Option ℕ => pointPair)
            (pointCorrespondence.reindex (Option.map (pointRealization.idx ∘ Φ.d))) univ,
          K.lim = X.toRegularChart hheat hconj ∧
            ∀ k, K.chart k = pointRealization.chart (Φ.d k) := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  have hheat := pointRealization_heatField X
  have hconj := pointRealization_conjugateField_of_heatField X
  exact ⟨Φ, Cs, X, hheat, hconj, X.exists_convergenceChart_of_conjugateTendsto hheat hconj
    pointRealization_isSmooth (pointRealization_conjugateTendsto X hheat hconj)⟩

/-- **The density line of Theorem 9.21(a) for `pointRealization`, closed** (R-A0E's
`point_nonterminalDensity_tendsto` without its premise `hf`): with `Setting`
(`pointPair_setting`), the supplier's densities of the conjugate heat flows (Definition 9.11(5),
Claim 9.23.4(a)) read through the stage maps converge in `C^∞_loc` to the limit density on
`interior φ_∞.times` (`ConvergenceChart.nonterminalDensity_tendsto` at the atlas member built
with `pointRealization_conjugateTendsto`). -/
theorem pointRealization_nonterminalDensity_tendsto :
    ∃ Φ : LimitMap pointRealization, ∃ Cs : ℝ, ∃ X : KernelExtension Φ Cs,
      ∃ hheat : X.HeatField, ∃ hconj : X.ConjugateField,
        CInfLocConvergesOn (n := (X.toRegularChart hheat hconj).dim)
          {z | z.1 ∈ interior (X.toRegularChart hheat hconj).times}
          (fun k => pullFun (pointRealization.chart (Φ.d k)) (X.stageMap hheat hconj k)
            (nonterminalDensity (pointPair_setting.ordConnected_times (some k))
              pointPair.conjugate))
          (pullFun (X.toRegularChart hheat hconj) id
            (nonterminalDensity (pointPair_setting.ordConnected_times none)
              pointPair.conjugate)) := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  have hheat := pointRealization_heatField X
  have hconj := pointRealization_conjugateField_of_heatField X
  exact ⟨Φ, Cs, X, hheat, hconj,
    (X.toConvergenceChart hheat hconj pointRealization_isSmooth
      (X.convergesIff_toRegularChart_comp hheat hconj)
      (pointRealization_conjugateTendsto X hheat hconj)).nonterminalDensity_tendsto
      (pointPair_setting.comp_strictMono
        (pointRealization.strictMono_idx.comp Φ.strictMono_d))⟩

end Point

section AirCall

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {rc : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier} {hrc : 0 < rc} {r₁ R₁ : ℝ}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hrc r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}

/-- **Air's call with `rcases`**: with the chart dimension `n` a section variable, the hereditary
Theorem 9.21(f) for `φ_∞` of a chart realization (A0d's `hf`) follows by
`rcases Nat.eq_zero_or_pos n with h0 | hn`, passing `h0 : n = 0` to
`conjugateTendsto_toRegularChart_zero` (no `subst`); the branch `n > 0` (lane L7F, on another
branch) is the hypothesis `hpos`. -/
example {Φ : LimitMap D} {Cs : ℝ} (X : KernelExtension Φ Cs) (hheat : X.HeatField)
    (hconj : X.ConjugateField) (h : D.IsChartRealization ψ hn yk)
    (hpos : 0 < n → ∀ κ : ℕ → ℕ, StrictMono κ →
      ConjugateTendsto (fun o => P ((o.map κ).map (D.idx ∘ Φ.d)))
        ((C.reindex (Option.map (D.idx ∘ Φ.d))).reindex (Option.map κ))
        (X.toRegularChart hheat hconj) (fun k => D.chart (Φ.d (κ k)))
        (fun k => X.stageMap hheat hconj (κ k))) :
    ∀ κ : ℕ → ℕ, StrictMono κ →
      ConjugateTendsto (fun o => P ((o.map κ).map (D.idx ∘ Φ.d)))
        ((C.reindex (Option.map (D.idx ∘ Φ.d))).reindex (Option.map κ))
        (X.toRegularChart hheat hconj) (fun k => D.chart (Φ.d (κ k)))
        (fun k => X.stageMap hheat hconj (κ k)) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn0
  · exact X.conjugateTendsto_toRegularChart_zero h0 hheat hconj h.isSmooth
  · exact hpos hn0

/-- **Air's call with `obtain rfl`**: after `obtain rfl | hn := Nat.eq_zero_or_pos n` the section
variable `n` is replaced by `0`, and `conjugateTendsto_toRegularChart_zero` is called with `rfl`;
the atlas member then follows (`exists_convergenceChart_of_isChartRealization_zero`). -/
example {Φ : LimitMap D} {Cs : ℝ} (X : KernelExtension Φ Cs) (hheat : X.HeatField)
    (hconj : X.ConjugateField) (h : D.IsChartRealization ψ hn yk)
    (hpos : 0 < n → ∀ κ : ℕ → ℕ, StrictMono κ →
      ConjugateTendsto (fun o => P ((o.map κ).map (D.idx ∘ Φ.d)))
        ((C.reindex (Option.map (D.idx ∘ Φ.d))).reindex (Option.map κ))
        (X.toRegularChart hheat hconj) (fun k => D.chart (Φ.d (κ k)))
        (fun k => X.stageMap hheat hconj (κ k))) :
    ∃ K : ConvergenceChart (fun o => P (o.map (D.idx ∘ Φ.d)))
        (C.reindex (Option.map (D.idx ∘ Φ.d))) J,
      K.lim = X.toRegularChart hheat hconj ∧ ∀ k, K.chart k = D.chart (Φ.d k) := by
  obtain rfl | hn0 := Nat.eq_zero_or_pos n
  · exact X.exists_convergenceChart_of_isChartRealization_zero rfl hheat hconj h
  · exact X.exists_convergenceChart_of_conjugateTendsto hheat hconj h.isSmooth (hpos hn0)

end AirCall

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end

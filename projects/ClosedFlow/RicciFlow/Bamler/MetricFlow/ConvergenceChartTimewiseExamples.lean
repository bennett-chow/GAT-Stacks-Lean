/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartTimewise
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAdapterExamples
import RicciFlow.Bamler.MetricFlow.ConvergenceChartZeroDimConjugateExamples
import RicciFlow.Bamler.MetricFlow.RegularChartMeasureExamples
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicExamples

/-!
# Checks of Theorem 9.21(d) chartwise (atlas lane A4)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 9.21(d)
(`Thm_smooth_convergence_d`), in the atlas form of `ConvergenceChartTimewise` (lane A4, the related development
review notes).

- **Contract check**: F0's frozen `TimewiseTendsto K`, unfolded, by `Iff.rfl`, so that the
  headline `ConvergenceChart.timewise_tendsto` proves exactly the frozen statement.
- `pointRealization_timewiseTendsto` (**non-vacuity of the headline**): the atlas member of A0d's
  adapter for the `0`-dimensional realization `pointRealization`
  (`pointRealization_exists_convergenceChart_unconditional`, with (f) from S7, IC-116)
  satisfies `TimewiseTendsto`, by the headline with the standing assumptions of the constant
  one-point sequence along the member's subsequence (R-AIR17 A3).
- `onePointChart_exists_gt_mem_times`: the hypotheses of the forward-time lemma
  `RegularChart.exists_gt_mem_times_of_isHConcentrated` hold for the one-point flow pair.
- `sphereChart_exists_curvDerivNorm_le`: `RegularChart.exists_curvDerivNorm_le_of_isCompact` on
  the shrinking round sphere, over the slab `[-2, -1]`.

All results are label P (checks).
-/

open Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence.ConvergenceChartTimewiseExamples

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Contract check**: F0's frozen `TimewiseTendsto` (Theorem 9.21(d) chartwise), unfolded. -/
example (K : ConvergenceChart P C J) : TimewiseTendsto K ↔
    ∀ (ns : ℕ → ℕ), StrictMono ns → ∀ (t : ℝ) (ht : t ∈ K.lim.times),
      MetricFlowPair.ConvergesWithinOnCompacts (fun o => P (o.map ns))
        (C.reindex (Option.map ns)) (J ∪ {t}) →
      (∀ tm, IsGreatest (I none) tm → t < tm) →
      ∀ L : Set K.lim.Carrier, IsCompact L → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ p ∈ L,
        ∃ (hn : t ∈ (K.chart (ns k)).times) (hc : t ∈ C.commonTimes (some (ns k)) none),
          edist (C.embedding (some (ns k)) ⟨t, hc.1⟩
              ((K.chart (ns k)).slice ⟨t, hn⟩ (K.toCarrier (ns k) p)))
            (C.embedding none ⟨t, hc.2⟩ (K.lim.slice ⟨t, ht⟩ p)) < ENNReal.ofReal ε :=
  Iff.rfl

/-- The headline is stated for every member under `Setting` alone. -/
example {H : ℝ≥0} (hS : Setting P C J H) (K : ConvergenceChart P C J) : TimewiseTendsto K :=
  K.timewise_tendsto hS

open Lemma923Map Lemma923Map.Examples

/-- **Non-vacuity of Theorem 9.21(d) chartwise** (label P): for the `0`-dimensional realization
`pointRealization`, there are limit maps and an extension with `HeatField` and `ConjugateField`
proved and an atlas member of A0d's adapter (limit chart `φ_∞`) that satisfies `TimewiseTendsto`.
The member is `pointRealization_exists_convergenceChart_unconditional` (its (f) from S7, IC-116;
R-AIR17 A3). -/
theorem pointRealization_timewiseTendsto :
    ∃ Φ : LimitMap pointRealization, ∃ Cs : ℝ, ∃ X : KernelExtension Φ Cs,
      ∃ hheat : X.HeatField, ∃ hconj : X.ConjugateField,
        ∃ K : ConvergenceChart (fun _ : Option ℕ => pointPair)
            (pointCorrespondence.reindex (Option.map (pointRealization.idx ∘ Φ.d))) univ,
          K.lim = X.toRegularChart hheat hconj ∧ TimewiseTendsto K := by
  obtain ⟨Φ, Cs, X, hheat, hconj, K, hK, -⟩ :=
    pointRealization_exists_convergenceChart_unconditional
  exact ⟨Φ, Cs, X, hheat, hconj, K, hK, K.timewise_tendsto
    (pointPair_setting.comp_strictMono (pointRealization.strictMono_idx.comp Φ.strictMono_d))⟩

/-- **The forward-time lemma on the one-point flow pair** (label P): the hypotheses of
`RegularChart.exists_gt_mem_times_of_isHConcentrated` hold for the one-point flow over `ℝ`
(`0`-concentrated, with the full-support conjugate heat flow of `pointPair`) and its chart
`onePointChart`, at every time. -/
theorem onePointChart_exists_gt_mem_times (t : ℝ) : ∃ s ∈ onePointChart.times, t < s :=
  onePointChart.exists_gt_mem_times_of_isHConcentrated ordConnected_univ
    (fun s _ => ⟨s - 1, mem_univ _, by linarith⟩) (onePoint_isHConcentrated univ 0)
    pointPair.conjugate pointPair.fullSupport (0 : EuclideanSpace ℝ (Fin 0)) (mem_univ t)
    ⟨t + 1, mem_univ _, by linarith⟩

open Bamler.SmoothFlow.ShrinkingRoundSphere in
/-- **`|Rm|` on a compact slab of the shrinking round sphere** (label P): the curvature of the
identity chart of `sphereFlow` is bounded on `[-2, -1] × S²`
(`RegularChart.exists_curvDerivNorm_le_of_isCompact`). -/
theorem sphereChart_exists_curvDerivNorm_le :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ s ∈ Icc (-2 : ℝ) (-1), ∀ y : S2,
      curvDerivNorm 0 (sphereChart.metric s) y ≤ C₀ := by
  obtain ⟨C₀, h0, h⟩ := sphereChart.exists_curvDerivNorm_le_of_isCompact
    (show (-2 : ℝ) ∈ Iio 0 by norm_num) (show (-1 : ℝ) ∈ Iio 0 by norm_num) (by norm_num)
    (isCompact_univ : IsCompact (univ : Set S2))
  exact ⟨C₀, h0, fun s hs y => h s hs y (mem_univ y)⟩

end Bamler.MetricFlow.SmoothConvergence.ConvergenceChartTimewiseExamples

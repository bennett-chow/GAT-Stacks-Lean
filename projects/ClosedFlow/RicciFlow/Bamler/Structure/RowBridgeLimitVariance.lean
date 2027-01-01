/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowBridgeLimitVarianceTruncation
import RicciFlow.Bamler.Structure.RowBridgeLimitChildren
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting
import RicciFlow.Bamler.MetricFlow.ConjugateFlowTimewise
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepoint
import RicciFlow.Bamler.MetricFlow.ConjugateVarianceBoundary

/-! # The variance of `μ_∞`: `Var(μ_{∞,t}) ≤ H_n |t|`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.647–648: `ν_{x_max;t} = μ_{∞,t}` is an
`H_n`-concentrated kernel. `rowBridgeLimitVariance` proves `RowBridgeLimitVarianceStatement`.

*Proof.* Fix `s < 0` and `b = s/2`. On `[s, b]` the backward kernels `ν_{x'ᵢ,t'ᵢ;·}` converge
within `L.C` to `μ_∞` (`ConvergesToFinal`); after one subsequence the convergence is time-wise
off a null set (Theorem 6.15(a)), so it holds at some `T ∈ (s, b)`. There the row kernels have
`Var ≤ H_n (t'ᵢ - T)` (`H_n`-concentration of the rows, `x = y = x'ᵢ`), and the truncated
variance passes to the primal `W₁` limit in the (possibly nonseparable) ambient slice of
`L.C` (`RowBridgeLimitVarianceTruncation.lean`); hence `Var(μ_{∞,T}) ≤ H_n (0 - T)`.
Concentration of `L.limit` propagates this back: `Var(μ_{∞,s}) ≤ Var(μ_{∞,T}) + H_n (T - s)`.
No separability of the ambient slices is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

open RowBridgeLimitVariance

/-- One comparison: a row measure of variance `≤ V`, `W₁`-within `ε` of the limit measure after
isometric embeddings, bounds the truncated variance of the limit measure. -/
private theorem truncVariance_le_of_wasserstein {X Y Z : Type} [MetricSpace X]
    [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] (_ : BorelSpace X) (_ : BorelSpace Y)
    {ρ : ProbabilityMeasure X}
    {ν : ProbabilityMeasure Y} {e : X → Z} {f : Y → Z} {ε : ℝ≥0∞}
    (hW : wassersteinOnePrimal (ρ.map e) (ν.map f) ≤ ε) (he : Isometry e) (hf : Isometry f)
    (M : ℕ) {V : ℝ≥0∞} (hV : MeasureTheory.metricVariance (ρ : Measure X) ρ ≤ V) :
    truncVariance M (ν : Measure Y) ≤
      V + ((2 * M : ℕ) : ℝ≥0) * ε + ((2 * M : ℕ) : ℝ≥0) * ε := by
  have h := truncVariance_le_add M (ρ.map e) (ν.map f)
  rw [truncVariance_map_isometry M ρ he, truncVariance_map_isometry M ν hf] at h
  refine h.trans ?_
  gcongr
  exact (truncVariance_le_metricVariance M _).trans hV

/-- The self-variance of a backward kernel of an `H`-concentrated flow. -/
private theorem kernel_self_variance_le {I : Set ℝ} (F : MetricFlow.{0} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t) (x : F.Slice t) :
    MeasureTheory.metricVariance (F.kernel s t hst x) (F.kernel s t hst x) ≤
      ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) := by
  have h := hF s t hst x x
  rw [edist_self] at h
  simpa using h

/-- **`Var(μ_{∞,t}) ≤ H_n |t|`** (Bamler III, l.647–648). -/
theorem rowBridgeLimitVariance (n : ℕ) [NeZero n] : RowBridgeLimitVarianceStatement n := by
  intro Y₀ τ₀ L t' x' hconv s
  have hmem : ∀ r : ℝ, r < 0 → r ∈ L.limit.times := fun r hr => by
    rw [L.times_eq]
    exact ⟨hr, ENNReal.ofReal_lt_top⟩
  have hs0 : (s : ℝ) < 0 := (L.limit.subset s.2).1
  have hsb : (s : ℝ) < s / 2 := by linarith
  have hIcc : Icc (s : ℝ) (s / 2) ⊆ L.finalTimes t' none := fun r hr => hmem r (by linarith [hr.2])
  obtain ⟨κ, hκ, N, hN, -, hgood⟩ := (hconv.2 s (s / 2) hIcc).exists_subsequence_timewise
  obtain ⟨T, hT, hTN⟩ := exists_mem_Ioo_notMem_of_null hsb hN
  have hT0 : T < 0 := by linarith [hT.2]
  have hTS : T ∈ L.finalTimes t' none := hmem T hT0
  have hTA : T ∈ limitTimes ⊤ ∩ Icc (s : ℝ) (s / 2) :=
    ⟨⟨hT0, ENNReal.ofReal_lt_top⟩, hT.1.le, hT.2.le⟩
  have hc := (hgood T ⟨⟨hTS, hTA⟩, hTN⟩).eventually_wassersteinOnePrimal_le (t := T) (Or.inr rfl)
  set H : ℝ≥0 := bamlerHn n with hH_def
  -- the comparison at a fixed truncation level and tolerance
  have key : ∀ (M : ℕ) (ε : ℝ≥0∞), 0 < ε → ∀ᶠ k in atTop,
      truncVariance M (L.limit.conjugate.probability ⟨T, hTS⟩).toMeasure
        ≤ ENNReal.ofReal ((H : ℝ) * ((t' (κ k) : ℝ) - T)) + ((2 * M : ℕ) : ℝ≥0) * ε +
          ((2 * M : ℕ) : ℝ≥0) * ε := by
    intro M ε hε
    filter_upwards [hc.1, hc.2 ε hε] with k hk hW
    have hW' := hW hk.1 hTS hk.2
    refine truncVariance_le_of_wasserstein (MetricFlow.borelSpace _ _)
      (MetricFlow.borelSpace _ _) hW' (Correspondence.isometry_embedding _ _ _)
      (Correspondence.isometry_embedding _ _ _) M ?_
    have hle : (T : ℝ) ≤ (t' (κ k) : ℝ) := hk.1.2.le
    exact kernel_self_variance_le _ (L.pairs_isHConcentrated (some (κ k)))
      ⟨T, L.finalTimes_subset t' (some (κ k)) hk.1⟩ (t' (κ k)) hle (x' (κ k))
  have hTV : L.limit.conjugate.variance ⟨T, hTS⟩ ≤ ENNReal.ofReal ((H : ℝ) * (0 - T)) := by
    unfold ConjugateHeatFlow.variance
    refine metricVariance_le_of_truncVariance_le _ fun M => ?_
    set c : ℝ≥0∞ := (((2 * M : ℕ) : ℝ≥0) : ℝ≥0∞)
    have hlim : ∀ ε : ℝ≥0∞, 0 < ε → truncVariance M
        (L.limit.conjugate.probability ⟨T, hTS⟩).toMeasure ≤
          ENNReal.ofReal ((H : ℝ) * (0 - T)) + c * ε + c * ε := by
      intro ε hε
      refine ge_of_tendsto ?_ (key M ε hε)
      exact ((ENNReal.tendsto_ofReal
        (((hconv.1.comp hκ.tendsto_atTop).sub_const T).const_mul (H : ℝ))).add
          tendsto_const_nhds).add tendsto_const_nhds
    have h0 := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (ENNReal.coe_ne_top : c ≠ ∞))
    rw [mul_zero] at h0
    have h1 := ((tendsto_const_nhds (x := ENNReal.ofReal ((H : ℝ) * (0 - T)))).add h0).add h0
    rw [add_zero, add_zero] at h1
    exact ge_of_tendsto h1 (Eventually.of_forall fun j =>
      hlim _ (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top j)))
  have hsT : s ≤ (⟨T, hTS⟩ : L.limit.times) := show (s : ℝ) ≤ T from hT.1.le
  have hprop := MetricFlow.variance_le L.limit.flow L.hConcentrated L.limit.conjugate
    L.limit.conjugate s ⟨T, hTS⟩ hsT
  calc L.limit.conjugate.variance s
      ≤ L.limit.conjugate.variance ⟨T, hTS⟩ + ENNReal.ofReal ((H : ℝ) * (T - s)) := by
        unfold ConjugateHeatFlow.variance
        exact hprop
    _ ≤ ENNReal.ofReal ((H : ℝ) * (0 - T)) + ENNReal.ofReal ((H : ℝ) * (T - s)) := by
      gcongr
    _ = ENNReal.ofReal ((H : ℝ) * (0 - s)) := by
      rw [← ENNReal.ofReal_add (mul_nonneg H.coe_nonneg (by linarith))
        (mul_nonneg H.coe_nonneg (by linarith [hT.1]))]
      congr 1
      ring

end RicciFlow.Bamler.Structure

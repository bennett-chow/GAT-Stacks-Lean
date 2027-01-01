/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.MetricSpace.Closeds

/-! Weak probability limits are carried by the actual compact Hausdorff limit. -/
noncomputable section
open Set Metric Filter Topology TopologicalSpace
open scoped NNReal ENNReal
namespace MeasureTheory
namespace FiniteMeasure

/-- Full mass on converging compact sets passes to the actual compact Hausdorff
limit under weak convergence. No null-boundary assumption is needed. -/
theorem measure_eq_mass_of_tendsto_hausdorff
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {F : ℕ → NonemptyCompacts Z} {L : NonemptyCompacts Z}
    (hF : Tendsto F atTop (𝓝 L)) {μs : ℕ → FiniteMeasure Z}
    {μ : FiniteMeasure Z} (hμ : Tendsto μs atTop (𝓝 μ))
    (hmass : ∀ n, (μs n : Measure Z) (F n : Set Z) = (μs n : Measure Z) univ) :
    (μ : Measure Z) (L : Set Z) = (μ : Measure Z) univ := by
  have htotal : Tendsto (fun n => (μs n : Measure Z) univ) atTop
      (𝓝 ((μ : Measure Z) univ)) := by
    simpa only [Function.comp_def, ennreal_mass] using!
      (ENNReal.continuous_coe.tendsto μ.mass).comp hμ.mass
  have hfull (ε : ℝ) (hε : 0 < ε) :
      (μ : Measure Z) (cthickening ε (L : Set Z)) = (μ : Measure Z) univ := by
    have hnear : ∀ᶠ n in atTop, dist (F n) L < ε :=
      (tendsto_iff_dist_tendsto_zero.mp hF).eventually (Iio_mem_nhds hε)
    have hev : ∀ᶠ n in atTop,
        (μs n : Measure Z) (cthickening ε (L : Set Z)) = (μs n : Measure Z) univ := by
      filter_upwards [hnear] with n hn
      apply le_antisymm (measure_mono (subset_univ _))
      rw [← hmass n]
      apply measure_mono
      intro x hx
      obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx hn
        (hausdorffEDist_ne_top_of_nonempty_of_bounded
          (F n).nonempty L.nonempty (F n).isCompact.isBounded L.isCompact.isBounded)
      exact mem_cthickening_of_dist_le x y ε _ hy hxy.le
    have hl := limsup_measure_closed_le_of_tendsto hμ
      (isClosed_cthickening (δ := ε) (E := (L : Set Z)))
    have hls : atTop.limsup (fun n => (μs n : Measure Z)
        (cthickening ε (L : Set Z))) = (μ : Measure Z) univ := by
      rw [limsup_congr hev]
      exact htotal.limsup_eq
    rw [hls] at hl
    exact le_antisymm (measure_mono (subset_univ _)) hl
  have ht := tendsto_measure_cthickening_of_isClosed
    (μ := (μ : Measure Z)) (s := (L : Set Z))
    ⟨1, by norm_num, measure_ne_top _ _⟩ L.isCompact.isClosed
  have hseq := ht.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply le_antisymm (measure_mono (subset_univ _))
  apply ge_of_tendsto hseq
  exact Eventually.of_forall (fun n => (hfull (1 / ((n : ℝ) + 1)) (by positivity)).ge)

/-- Uniformly bounded finite measures on a compact ambient space admit a
weakly convergent subsequence carried by the actual Hausdorff limit. -/
theorem exists_tendsto_subseq_of_hausdorff_of_mass_le
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {F : ℕ → NonemptyCompacts Z} {L : NonemptyCompacts Z}
    (hF : Tendsto F atTop (𝓝 L)) (μs : ℕ → FiniteMeasure Z) {C : ℝ≥0}
    (hbound : ∀ n, (μs n).mass ≤ C)
    (hmass : ∀ n, (μs n : Measure Z) (F n : Set Z) = (μs n : Measure Z) univ) :
    ∃ μ : FiniteMeasure Z, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μs ∘ φ) atTop (𝓝 μ) ∧ μ.mass ≤ C ∧
      (μ : Measure Z) (L : Set Z) = (μ : Measure Z) univ := by
  let : Nonempty Z := ⟨L.nonempty.choose⟩
  obtain ⟨c, hc, φ, hφ, hmassconv⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) C)).tendsto_subseq (fun n => ⟨zero_le, hbound n⟩)
  obtain ⟨ν, ψ, hψ, hν⟩ := CompactSpace.tendsto_subseq (fun n => (μs (φ n)).normalize)
  let μ := c • ν.toFiniteMeasure
  have hconv : Tendsto (μs ∘ (φ ∘ ψ)) atTop (𝓝 μ) := by
    have hnorm := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hν
    have hh := (hmassconv.comp hψ.tendsto_atTop).smul hnorm
    exact hh.congr (fun n => (μs (φ (ψ n))).self_eq_mass_smul_normalize.symm)
  have hC : μ.mass ≤ C := by
    simpa only [μ, mass, smul_apply, smul_eq_mul,
      ProbabilityMeasure.toFiniteMeasure_apply, ProbabilityMeasure.coeFn_univ, mul_one] using hc.2
  exact ⟨μ, φ ∘ ψ, hφ.comp hψ, hconv, hC, measure_eq_mass_of_tendsto_hausdorff
    (hF.comp (hφ.comp hψ).tendsto_atTop) hconv (fun n => hmass (φ (ψ n)))⟩

end FiniteMeasure

namespace ProbabilityMeasure
/-- Full mass on converging compact sets passes to the actual compact Hausdorff
limit under weak convergence. No null-boundary assumption is needed. -/
theorem measure_eq_one_of_tendsto_hausdorff
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {F : ℕ → NonemptyCompacts Z} {L : NonemptyCompacts Z}
    (hF : Tendsto F atTop (𝓝 L)) {μs : ℕ → ProbabilityMeasure Z}
    {μ : ProbabilityMeasure Z} (hμ : Tendsto μs atTop (𝓝 μ))
    (hmass : ∀ n, (μs n : Measure Z) (F n : Set Z) = 1) :
    (μ : Measure Z) (L : Set Z) = 1 := by
  have h := FiniteMeasure.measure_eq_mass_of_tendsto_hausdorff hF
    ((tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hμ)
    (fun n => by simpa only [Function.comp_apply, toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      measure_univ] using hmass n)
  simpa only [toMeasure_comp_toFiniteMeasure_eq_toMeasure, measure_univ] using h

/-- On a compact ambient metric space, probabilities carried by Hausdorff-
convergent compact sets have a weakly convergent subsequence carried by the limit. -/
theorem exists_tendsto_subseq_of_hausdorff
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {F : ℕ → NonemptyCompacts Z} {L : NonemptyCompacts Z}
    (hF : Tendsto F atTop (𝓝 L)) (μs : ℕ → ProbabilityMeasure Z)
    (hmass : ∀ n, (μs n : Measure Z) (F n : Set Z) = 1) :
    ∃ μ : ProbabilityMeasure Z, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μs ∘ φ) atTop (𝓝 μ) ∧ (μ : Measure Z) (L : Set Z) = 1 := by
  obtain ⟨μ, φ, hφ, hμ⟩ := CompactSpace.tendsto_subseq μs
  exact ⟨μ, φ, hφ, hμ, measure_eq_one_of_tendsto_hausdorff
    (hF.comp hφ.tendsto_atTop) hμ (fun n => hmass (φ n))⟩
end ProbabilityMeasure
end MeasureTheory

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569StructureSplit
import RicciFlow.Bamler.Structure.Thm1528NullSliceEveryProof
import RicciFlow.Bamler.Structure.Thm1528WindowChildrenClosed
import RicciFlow.Bamler.Structure.Thm1560WindowNullProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabLimitSliceConeProductProof

/-! # Theorem 15.69, child 3: the regular slices are dense (J742)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69 (`Thm_limit_from_selfsimilar`,
l.5581), used at l.5731 ("it extends to a dilation on `𝒳`") and l.5598 ("`X∞` the completion of
`(M∞, d_{g∞})`"); Theorem 15.28(b) (`Thm_SS_dimension_bound_limit`, l.4996, every `t ≠ 0` for
`Δ ≥ 3`) and Lemma 15.16(b) (`Lem_tdrrm`, Claim 15.17(a), l.4782).

## The bridge `{r̃ > 0} ⊆ ℛ`

`thm1528NullSliceEvery` makes `𝒮*_t = {r̃ = 0}_t` null, for a radius `r̃` of the sequence
(`IsThm1528Radius`). The inclusion `𝒮_t ⊆ 𝒮*_t` (equivalently `{r̃ > 0} ⊆ ℛ` at window times) is
the proved `thm1528RadiusSingular_of_chartRealization` over the proved chart realization
`limitRowWindowChartRealization`: a positive radius limit gives the bounds of Definition 9.20 on
the rows, so the window point lies in `ℛ*`, and `ℛ* ⊆ ℛ`. The radius exists along a subsequence
`φ ∘ ψ` (`thm1528RadiusSelection`); `R.flow`, hence `𝒮`, does not depend on the subsequence.

## Results

* `limitRow_conjugate_singularSlice_null`: `ν_t(𝒮_t) = 0` for the distinguished conjugate heat
  flow of a limit-row slab limit, at every `t < 0`, `Δ ≥ 3`, with no open hypothesis.
* `thm1569RegularSliceDense`: `Thm1569RegularSliceDenseStatement E n Δ`, by full support
  (`MetricFlowPair.dense_regularSlice_of_null_singularSlice`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ENNReal NNReal Topology

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`ν_t(𝒮_t) = 0` at every `t < 0`, `Δ ≥ 3`** (Theorem 15.28(b) with Lemma 15.16(b)), for the
distinguished conjugate heat flow of a limit-row slab limit. Pass to the subsequence `φ ∘ ψ`
carrying a radius `r̃` (`thm1528RadiusSelection`); in the window `(t - 1, 0)` of a far tail,
`{r̃ = 0}_t` has measure zero (`thm1528NullSliceEvery`) and contains `𝒮_t`
(`thm1528RadiusSingular_of_chartRealization`); measure zero in the sense of Definition 3.19 is
`ν_t`-null (`measure_eq_zero_iff_isMeasureZeroSubset`, later time `0`). -/
theorem limitRow_conjugate_singularSlice_null {n Δ : ℕ} [NeZero (Module.finrank ℝ E)]
    (hn : Module.finrank ℝ E = n) (hΔ : CanonicalSplittingRegularity.{u} n Δ) (h3 : 3 ≤ Δ)
    {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) (t : R.times) (ht : (t : ℝ) < 0) :
    (R.conjugate.probability t : Measure (R.flow.Slice t))
      {x | (⟨t, x⟩ : R.flow.SpaceTime) ∉ R.flow.regularPart} = 0 := by
  obtain ⟨ψ, hψ, rad, hrad⟩ := thm1528RadiusSelection (E := E) Y Z hlim φ R C hZ
  have hZ' := isLimitRowSlabLimit_subseq hZ hψ
  obtain ⟨N, hN⟩ := hZ'.exists_setting_restrict hlim ((t : ℝ) - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hradN := hrad _ N hlt hS
  have htw : (t : ℝ) ∈ Ioo ((t : ℝ) - 1) 0 := ⟨by linarith, ht⟩
  have h0 := thm1528NullSliceEvery (E := E) hn hΔ h3 Y Z hlim (φ ∘ ψ) R _ hZ' _ N hlt hS rad
    hradN t htw
  have hmem : (0 : ℝ) ∈ R.times := (Set.ext_iff.mp hZ.2.1 0).2 (mem_Iic.2 le_rfl)
  have hts : t < (⟨0, hmem⟩ : R.times) := ht
  refine (ConjugateHeatFlow.measure_eq_zero_iff_isMeasureZeroSubset R.conjugate hts _).2
    (h0.mono ?_)
  intro x hx
  exact ⟨htw, thm1528RadiusSingular_of_chartRealization limitRowWindowChartRealization Y Z hlim
    (φ ∘ ψ) R _ hZ' _ N hlt hS rad hradN _ hx htw⟩

/-- **Theorem 15.69, child 3: `ℛ_t` is dense in `𝒳_t` for `t < 0`**
(`Thm1569RegularSliceDenseStatement`). `ν_{x₀;t}(𝒮_t) = 0` (`Δ ≥ 4 ≥ 3`,
`limitRow_conjugate_singularSlice_null`) and `ν_{x₀;t}` has full support. -/
theorem thm1569RegularSliceDense {n Δ : ℕ} : Thm1569RegularSliceDenseStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ _ t
  exact MetricFlowPair.dense_regularSlice_of_null_singularSlice R ⟨t, t.2.2⟩
    (limitRow_conjugate_singularSlice_null hn hcsr (by omega) hlim hZ ⟨t, t.2.2⟩ t.2.1)

end RicciFlow.Bamler.Structure

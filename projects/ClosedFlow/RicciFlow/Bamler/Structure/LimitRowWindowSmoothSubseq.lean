/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWindowSmoothSubseqPiece
import RicciFlow.Bamler.Structure.Thm1560WindowNullProof

/-! # The subsequence principle for `ℛ*` on limit-row windows

Bamler II (Inventiones 2023), Definition 9.20; Bamler III, arXiv:2009.03243v2, Lemma 15.16
(`Lem_tdrrm`). `LimitRowWindowSmoothSubseqStatement`: if along every subsequence `ψ` of a
limit-row slab limit `(φ, R, C)` there is a further subsequence `ψ'` and a far tail `M'` whose
window `(a, 0)` has the point `z` in its smooth set `ℛ*`, then `z` lies in `ℛ*` of the window
of `(φ, M)`.

## The argument (`limitRowWindowSmoothSubseq_of_smoothRadius`)

`ℛ*` is witnessed by one scale and one sequence (`Witness`), so the principle goes through a
scalar: the row curvature radii `ρ_k = r_Rm(x_k)` along a window family `x_k → z`
(`exists_pointConvergesWithin_of_full_times`). If `liminf ρ = 0`, extract `ψ` with
`ρ ≤ 1/(n+1)` at the `n`-th index and `ψ ≥ M`; the hypothesis gives `ψ'`, `M'` with `z ∈ ℛ*`
of the window of `φ ∘ ψ ∘ ψ'`; the family `x` restricted to that window
(`exists_limitRowWindow_subseq_family`) converges to `z`, so the child
`LimitRowWindowSmoothRadiusStatement` gives positive `liminf` of its radii, which tend to `0`.
Hence `liminf ρ > 0`, and the proved chart realization (`limitRowWindowChartRealization`) with
`isSmoothAt_of_eventually_chart_bounds` puts `z` in `ℛ*` (as in
`limitRowWindowStarRadiusZero`).

## Children

* `LimitRowWindowSmoothRadiusStatement` (`LimitRowWindowSmoothSubseqPiece.lean`), witness
  independence of Definition 9.20 on one window.

No radius transfer, Nash transfer or `ℛ ⊆ ℛ*` statement is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **The subsequence principle for `ℛ*` on limit-row windows.** If along every subsequence
`ψ` there is a further subsequence `ψ'` and a tail `M'` with window `Setting` such that the
window point of `z` lies in `ℛ*` of the window of `φ ∘ (ψ ∘ ψ')` (correspondence `C` reindexed
along `ψ ∘ ψ'`), then the window point of `z` lies in `ℛ*` of the window of `(φ, M)`. -/
def LimitRowWindowSmoothSubseqStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ)
      (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
          (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
      (z : R.flow.SpaceTime) (hsw : (z.time : ℝ) ∈ Ioo a 0),
      (∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ (M' : ℕ)
        (hS' : Setting (limitRowWindow Z (φ ∘ (ψ ∘ ψ')) R M' a)
          (limitRowWindowCorrespondence Z (φ ∘ (ψ ∘ ψ')) R
            (thm1528SubseqCorrespondence Z φ R C (ψ ∘ ψ')) M' a)
          (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
        (hIn' : ∀ o, (limitRowWindow Z (φ ∘ (ψ ∘ ψ')) R M' a o).times.Nontrivial),
        limitRowWindowPoint Z (φ ∘ (ψ ∘ ψ')) R M' a z.time.2 hsw z.point ∈
          smoothSet (limitRowWindowCorrespondence Z (φ ∘ (ψ ∘ ψ')) R
            (thm1528SubseqCorrespondence Z φ R C (ψ ∘ ψ')) M' a) (∅ ∩ Ioo a 0)
            hS'.ordConnected_times hIn' hS'.regularPartsCompatible') →
      limitRowWindowPoint Z φ R M a z.time.2 hsw z.point ∈
        smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
          hS.ordConnected_times hIn hS.regularPartsCompatible'

/-- **The subsequence principle for `ℛ*` on limit-row windows, over witness independence**
(`LimitRowWindowSmoothRadiusStatement`). -/
theorem limitRowWindowSmoothSubseq_of_smoothRadius
    (hrad : LimitRowWindowSmoothRadiusStatement.{u} E) :
    LimitRowWindowSmoothSubseqStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hS hIn z hsw H
  obtain ⟨W, hW, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (hIn (some k)).nonempty) hS.hConcentrated
    (limitRowWindowPoint Z φ R M a z.time.2 hsw z.point)
  have hpos : 0 < liminf (limitRowWindowRadiusSeq Z φ R M a W) atTop := by
    by_contra h0
    have hl0 : liminf (limitRowWindowRadiusSeq Z φ R M a W) atTop = 0 :=
      nonpos_iff_eq_zero.1 (not_lt.1 h0)
    -- indices of rows: `f j` is the radius at the window index `j - M`
    let f : ℕ → ℝ≥0∞ := fun j => limitRowWindowRadiusSeq Z φ R M a W (j - M)
    have hfreq : ∀ n : ℕ, ∃ᶠ j in atTop, f j < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ∧ M ≤ j := by
      intro n
      have hn : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (by simp)
      have hfr := Filter.frequently_lt_of_liminf_lt (h := hl0.symm ▸ hn)
      rw [Filter.frequently_atTop] at hfr ⊢
      intro b
      obtain ⟨c, hc, hcf⟩ := hfr b
      refine ⟨c + M, by omega, ?_, by omega⟩
      change limitRowWindowRadiusSeq Z φ R M a W (c + M - M) < _
      rwa [Nat.add_sub_cancel]
    obtain ⟨ψ, hψ, hψP⟩ := Filter.extraction_forall_of_frequently hfreq
    obtain ⟨ψ', hψ', M', hS', hIn', hsm⟩ := H ψ hψ
    have hκ : StrictMono (ψ ∘ ψ') := hψ.comp hψ'
    obtain ⟨W', hW'0, hconv', hrad'⟩ := exists_limitRowWindow_subseq_family (C := C) hκ
      (fun k => (hψP (ψ' (k + M'))).2) W hconv
    have hsm' : W' none ∈ smoothSet (limitRowWindowCorrespondence Z (φ ∘ (ψ ∘ ψ')) R
        (thm1528SubseqCorrespondence Z φ R C (ψ ∘ ψ')) M' a) (∅ ∩ Ioo a 0)
        hS'.ordConnected_times hIn' hS'.regularPartsCompatible' := by
      rw [hW'0, hW]
      exact hsm
    have hp := hrad Y Z hlim (φ ∘ (ψ ∘ ψ')) R (thm1528SubseqCorrespondence Z φ R C (ψ ∘ ψ'))
      (isLimitRowSlabLimit_subseq hZ hκ) a M' hS' hIn' W' hsm' hconv'
    change 0 < liminf (limitRowWindowRadiusSeq Z (φ ∘ (ψ ∘ ψ')) R M' a W') atTop at hp
    have hT : Tendsto (limitRowWindowRadiusSeq Z (φ ∘ (ψ ∘ ψ')) R M' a W') atTop (𝓝 0) := by
      have hg : Tendsto (fun k => ((ψ' (k + M') + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp
          ((tendsto_add_atTop_nat 1).comp (hψ'.tendsto_atTop.comp (tendsto_add_atTop_nat M')))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
        (fun _ => zero_le) fun k => ?_
      rw [hrad' k]
      exact (hψP (ψ' (k + M'))).1.le
    rw [hT.liminf_eq] at hp
    exact lt_irrefl _ hp
  obtain ⟨r, α, hr, hα, hc⟩ :=
    limitRowWindowChartRealization Y Z hlim φ R C hZ a M hS W hconv hpos
  have hsm : W none ∈ smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
      hS.ordConnected_times hIn hS.regularPartsCompatible' :=
    isSmoothAt_of_eventually_chart_bounds W hconv (limitRowWindow_htop (W none)) hr hα hc
  rw [hW] at hsm
  exact hsm

end RicciFlow.Bamler.Structure

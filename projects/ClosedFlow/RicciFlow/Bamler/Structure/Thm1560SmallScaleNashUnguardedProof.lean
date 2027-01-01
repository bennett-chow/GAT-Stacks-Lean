/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560WorldlineWiring
import RicciFlow.Bamler.Structure.Thm1560RegularStarDischarged
import RicciFlow.Bamler.Structure.Thm1528CoverViaPole
import RicciFlow.Bamler.Structure.LimitRowWindowRadiusTransferProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSubseqStarCoverUnif

/-! # Theorem 15.45(c) on the limit flow, without the `𝒮*` cover hypothesis

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (c) (l.5256),
the remark after it (l.5259–5261: at `Δ ≥ 3` the condition `eq_dnu_SS_0_condition` holds for
every `r`, by Theorem 15.28(b), `Thm_SS_dimension_bound_limit`, l.4996).

`thm1560SmallScaleNash_unguarded` proves `Thm1560SmallScaleNashStatement E n Δ`
(`Thm1560WorldlineProof.lean`) with no hypotheses. Work in the window `(t(x) - 1, 0)`.

* The lower half of 15.45(c)′ (`nashSmallScaleLowerBound'_proved`) gives `δ > 0` with
  `𝒩_x(r²) ≥ -ε` for every `r < δ` at which `ν_{x; t(x) - r²}(𝒮*) = 0`.
* At `Δ ≥ 3` that null condition holds for every `r` (`thm1560WindowNull_closed`), over
  Theorem 15.28(a) and the proved radius selection. The assumption `CSR(n, Δ)` gives `CSR(n, 3)`
  (`CanonicalSplittingRegularity.mono_delta`), and Theorem 15.28(a) at `Δ = 3` holds in every
  dimension (`thm1528Cover_three`: `n ≥ 1` by `thm1528Cover_of_pole_le`, `3 ≤ n + 2`, with the
  proved radius transfer; `n = 0` is vacuous).
* `r = min(δ/2, 1/2)` lies in the window, and `𝒩` is the same in the window and in the limit
  (`limitPointedNashRestrict`).

Not used: `NashRowStarCoverStatement'`, `NashTransferSmallScaleStatement'`,
`NashRowOriginalRadius*`, assertion (g) of `Lem_tdrrm`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 15.28(a) at `Δ = 3` in every dimension**, unconditionally: for `n ≥ 1` through the
pole-truncated Proposition 15.26 (`thm1528Cover_of_pole_le`, `3 ≤ n + 2`) with the proved radius
transfer, and for `n = 0` vacuously (`NeZero (finrank E)` with `finrank E = 0`). -/
theorem thm1528Cover_three {n : ℕ} : Thm1528CoverStatement.{u} E n 3 := by
  rcases n with _ | n
  · intro hne hn
    exact absurd hn (NeZero.ne _)
  · exact thm1528Cover_of_pole_le (by omega) limitRowWindowRadiusTransfer

/-- **The null condition `eq_dnu_SS_0_condition` on windows at `Δ = 3`**, unconditionally. -/
theorem thm1560WindowNull_three {n : ℕ} : Thm1560WindowNullStatement.{u} E n 3 :=
  thm1560WindowNull_closed thm1528Cover_three thm1528RadiusSelection

/-- **Theorem 15.45(c) on the limit flow (`Thm1560SmallScaleNashStatement`)**, with no
hypotheses: the lower half of 15.45(c)′ on the window `(t(x) - 1, 0)`, the null condition at
every scale (`Δ ≥ 3`, through `CSR(n, 3)`), and the restriction invariance of `𝒩`. -/
theorem thm1560SmallScaleNash_unguarded {n Δ : ℕ} :
    Thm1560SmallScaleNashStatement.{u} E n Δ := by
  intro _ hn hΔ h3 Y Z hlim φ R C hZ x hx hx0 ε hε
  set a : ℝ := (x.time : ℝ) - 1 with ha
  have ha0 : a < 0 := by linarith
  obtain ⟨N, hNs⟩ := hZ.exists_setting_restrict hlim a
  obtain ⟨hlt, hS⟩ := hNs N le_rfl
  have hIn := limitRowWindow_nontrivial ha0 hlt hS
  have hsw : (x.time : ℝ) ∈ Ioo a 0 := ⟨by linarith, hx0⟩
  let z : (limitRowWindow Z φ R N a none).flow.SpaceTime :=
    limitRowWindowPoint Z φ R N a x.time.2 hsw x.point
  have hzreg : z ∈ (limitRowWindow Z φ R N a none).flow.regularPart :=
    limitRowWindowPoint_mem_regularPart Z φ R hZ.2.1 N a x.time.2 hsw x.point hx
  obtain ⟨δ, hδ, hB⟩ := nashSmallScaleLowerBound'_proved E (limitRowWindow Z φ R N a)
    (limitRowWindowCorrespondence Z φ R C N a) (∅ ∩ Ioo a 0) hS hIn 1 Y one_pos
    (limitRowWindowNashSupportRow' Z φ R N a) ⟨0, fun _ => le_rfl⟩ z hzreg
    (limitRowWindow_htop z) ε hε
  set r : ℝ := min (δ / 2) (1 / 2) with hr_def
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr12 : r ≤ 1 / 2 := min_le_right _ _
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hZ.2.1]; exact h
  have hbase : (z.time : ℝ) - r ^ 2 ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times := by
    change (x.time : ℝ) - r ^ 2 ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times
    have h0 : (x.time : ℝ) - r ^ 2 < 0 := by linarith [sq_nonneg r]
    exact ⟨⟨h0.le, by linarith, h0⟩, hmem _ h0.le⟩
  have hnull := thm1560WindowNull_three hn (hΔ.mono_delta h3) le_rfl Y Z hlim φ R C hZ a N
    hlt hS hIn z r hr hbase
  have hNz := hB r hr hrδ hbase hnull
  have hI : R.times.OrdConnected := by rw [hZ.2.1]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hZ.2.1] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter hI
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  have heq := limitPointedNashRestrict R.flow inter_subset_right hI hIl hJ hopen hleft
    (Module.finrank ℝ E) z (r ^ 2) hbase
  refine ⟨r, hr, by linarith, ?_⟩
  rw [← hn]
  exact hNz.trans_eq heq

end RicciFlow.Bamler.Structure

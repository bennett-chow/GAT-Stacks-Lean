/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberConstancyChildren
import RicciFlow.Bamler.Structure.CentredBaseKernelChartTimeShiftForward
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicBall
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper

/-! # (κ1a), proved: forward transport of the window chart points along a link

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21: (b) `ψ_k^* ∂_t → ∂_t`, (c) convergence within `C` of regular points). The child (κ1a)
`CentredLimitWindowLinkTransportStatement` (`CentredLimitWindowFiberConstancyChildren.lean`).

Let the link chart `c'` carry `b` over `[-5/8, -1/2]`, with `c'(b, -5/8) = x` and
`c'(b, -1/2) = c(q', -1/2)`. Both endpoints are regular points (`x` is a point of the slice
manifold of the regular part, `c(q', -1/2)` an interior chart time of `c`), so they are
relatively open chart times of `c'` (`RegularChart.mem_openTimes_of_isRegularPoint`), hence all
of `[-5/8, -1/2]` is; below `0` relatively open in `Iic 0` is interior. The reach gives the
convergence of the chart points at `-5/8` to `c'(b, -5/8)`, and the proved forward transport
(`limitRowWorldlineForwardTransport`) carries it to `c'(b, -1/2) = c(q', -1/2)`. Every limit row
starts at or below `-1`, so every row contains `-5/8`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A closed interval of chart times whose endpoints are relatively open chart times lies in the
relative interior of the chart interval. -/
private theorem wlt_Icc_subset_openTimes {I : Set ℝ} {F : MetricFlow.{u} I}
    (χ : F.RegularChart) {a b : ℝ} (hsub : Icc a b ⊆ χ.times) (ha : a ∈ χ.openTimes)
    (hb : b ∈ χ.openTimes) : Icc a b ⊆ χ.openTimes := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · exact h1 ▸ ha
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · exact h2 ▸ hb
  exact ⟨hsub ht, mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Icc_mem_nhds h1 h2) hsub)⟩

/-- Every limit row starts at or below `-1`. -/
private theorem wlt_shiftStart_le {Y : ℝ} (Z : LimitRow.{u} E Y) : Z.shiftStart ≤ -1 := by
  have h0 := Z.tolerance_mem.1
  have h1 : 1 ≤ Z.tolerance⁻¹ := (one_le_inv₀ h0).2 Z.tolerance_mem.2.le
  simp only [LimitRow.shiftStart, splittingStart, one_pow, mul_one, zero_sub]
  linarith

/-- **Child (κ1a), proved.** -/
theorem centredLimitWindowLinkTransport : CentredLimitWindowLinkTransportStatement.{u} E := by
  intro _ _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim _ κ hκ c₀ q₀ hq₀ hc₀d hc₀t _ κ' hκ'
    c q hq yinf _ hint _ _ _ _ _ _ _ Lc hreach ψ _ yS _ _ _ Φ _ _ _ _ x q' hl
  obtain ⟨c', b, h₁, h₂, hI, h12, h58⟩ := hl
  have hreg12 : R.flow.IsRegularPoint (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) :=
    c.isRegularPoint (q', ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  have ho12 : (-1 / 2 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-1 / 2, h₁⟩) (h12 ▸ hreg12)
  have ho58 : (-5 / 8 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-5 / 8, h₂⟩)
      (h58 ▸ ((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart).2)
  have hIcc : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times := by
    rw [← uIcc_of_le (by norm_num)]
    exact hI
  have hO : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.openTimes :=
    wlt_Icc_subset_openTimes c' hIcc ho58 ho12
  have hint' : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior c'.times := by
    intro t ht
    have hR : R.times ∈ 𝓝 t := by
      rw [hlim.2.1]
      exact Iic_mem_nhds (by linarith [ht.2])
    have h := (hO ht).2
    rw [nhdsWithin_eq_nhds.2 hR] at h
    exact mem_interior_iff_mem_nhds.2 h
  have hconv := hreach x
  rw [← h58] at hconv
  have htr := limitRowWorldlineForwardTransport Y (h.limitRow Y hent)
    (h.limitRow_tolerance_tendsto Y hent) φ R C hlim (κ ∘ κ') (hκ.comp hκ')
    (fun n => Lc.chart ((κ ∘ κ') n) x) c' b (-5 / 8) (-1 / 2) h₂ h₁ (by norm_num) hint'
    (fun n => (wlt_shiftStart_le _).trans (by norm_num)) hconv
  rw [h12] at htr
  exact htr

end RicciFlow.Bamler.Structure

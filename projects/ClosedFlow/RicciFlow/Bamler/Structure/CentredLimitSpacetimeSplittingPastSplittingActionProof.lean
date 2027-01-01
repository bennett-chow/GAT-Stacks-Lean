/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingPastSplittingActionChildren

/-! # Proofs of children of (S3′)

Children of `pastSplittingAction'_of_children`
(`CentredLimitSpacetimeSplittingPastSplittingActionChildren.lean`) proved here:

* (S3′-d) `pastChartTimeConst'`: `y∞` is constant along chart worldlines at open times `< -1/2`.
  Since `R.times = Iic 0`, an open chart time `σ < -1/2` is an interior chart time, where
  `PastChartIdentities'` gives `HasDerivAt (fun σ => c.chartValue (y∞ a) σ b) 0 σ`; the open
  times `< -1/2` form an interval, so the chart value is constant on it
  (`constant_of_has_deriv_right_zero`).

`pastSplittingAction'_of_core_continuity_chart` is (S3′) over the three remaining children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology NNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (S3′-d), proved: `y∞` is constant along chart worldlines at open times `< -1/2`.** -/
theorem pastChartTimeConst' : PastChartTimeConstStatement'.{u} := by
  intro R htimes yinf hids c b τ τ' hτ hτ' hτl hτ'l a
  set J : Set ℝ := c.openTimes ∩ Iio (-1 / 2) with hJdef
  have hJ : J.OrdConnected := c.ordConnected_openTimes.inter ordConnected_Iio
  set g : ℝ → ℝ := fun σ => c.chartValue (yinf a) σ b with hg
  have hderiv : ∀ σ ∈ J, HasDerivAt g 0 σ := by
    rintro σ ⟨hσ, hσl⟩
    have hn : 𝓝[R.times] σ = 𝓝 σ := by
      rw [htimes]
      exact nhdsWithin_eq_nhds.2 (Iic_mem_nhds (by linarith [mem_Iio.1 hσl]))
    have hint : σ ∈ interior c.times := mem_interior_iff_mem_nhds.2 (hn ▸ hσ.2)
    exact hids.2.1 c σ hint hσl b a
  have hconst : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → g y = g x := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ J := hJ.out hx hy
    refine constant_of_has_deriv_right_zero (f := g) (a := x) (b := y) ?_ ?_ y
      (right_mem_Icc.2 hxy)
    · exact fun z hz => (hderiv z (hsub hz)).continuousAt.continuousWithinAt
    · exact fun z hz => (hderiv z (hsub (Ico_subset_Icc_self hz))).hasDerivWithinAt
  have hgτ : g τ = yinf a (c.toSpaceTime (b, τ)) := c.chartValue_of_mem (yinf a) τ.2 b
  have hgτ' : g τ' = yinf a (c.toSpaceTime (b, τ')) := c.chartValue_of_mem (yinf a) τ'.2 b
  rw [← hgτ, ← hgτ']
  rcases le_total (τ : ℝ) τ' with h | h
  · exact (hconst _ ⟨hτ, hτl⟩ _ ⟨hτ', hτ'l⟩ h).symm
  · exact hconst _ ⟨hτ', hτ'l⟩ _ ⟨hτ, hτl⟩ h

/-- **(S3′) over (S3′-a), (S3′-b), (S3′-c)**, with (S3′-d) proved (`pastChartTimeConst'`). -/
theorem pastSplittingAction'_of_core_continuity_chart (hA : PastSliceActionCoreStatement'.{u})
    (hB : PastSliceActionContinuityStatement'.{u}) (hC : PastSliceActionChartStatement'.{u}) :
    PastSplittingActionStatement'.{u} :=
  pastSplittingAction'_of_children hA hB hC pastChartTimeConst'

end RicciFlow.Bamler.Structure

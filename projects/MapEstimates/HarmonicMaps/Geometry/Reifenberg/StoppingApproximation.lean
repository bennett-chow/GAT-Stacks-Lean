/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitApproximation
import HarmonicMaps.Analysis.Convex.ApproximationClipping

/-!
# Approximation below a positive stopping scale

The actual limit retains bilateral approximation on the finite interval from
c(x)/100 to c(x), using one strictly admissible original reference plane.
Source: Chow--Jiang--Naber, Chapter 6, working revision 2026-10-24-v42,
`c:reifenberg:below_cutoff_approximation`.
This supplies only the geometric comparison needed when reducing a stopping
radius. It does not transfer symmetry, energy pinching, or a removed tube.
-/
open Set Metric
open scoped NNReal ENNReal
noncomputable section

namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The actual limit admits same-ball approximation throughout the finite band
below its positive cutoff, over one fixed strict reference plane. The single
smallness budget implies the earlier finite-graph budget. -/
theorem hausdorffEDist_range_limitMap_inter_ball_le_below_cutoff
    {x : E} (hx : x ∈ range (d.limitMap hF) ∩ ball (0 : E) 1)
    (hc : 0 < c x) :
    let K := 33000 * (graphBound M₁ M₂ : ℝ) + 4
    K * (δ : ℝ) ≤ 1 / 1000 →
      ∀ s : ℝ, c x / 100 ≤ s → s ≤ c x →
        let ρ := min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2)
        hausdorffEDist (range (d.limitMap hF) ∩ ball x s)
          ((L x ρ : Set E) ∩ ball x s) ≤ ENNReal.ofReal (404 * K * (δ : ℝ) * s) := by
  let A : ℝ := graphBound M₁ M₂
  let K : ℝ := 33000 * A + 4
  dsimp only
  intro hbudget s hslo hshi
  change K * (δ : ℝ) ≤ 1 / 1000 at hbudget
  have hA : 0 ≤ A := (graphBound M₁ M₂).coe_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKδ : 0 ≤ K * (δ : ℝ) := mul_nonneg hK δ.coe_nonneg
  have hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000 := by
    apply NNReal.coe_le_coe.mp
    change A * (δ : ℝ) ≤ 1 / 100000
    dsimp only [K] at hbudget
    nlinarith only [hbudget, δ.coe_nonneg]
  let ρ := min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2)
  have hc2 := (hF.cutoff_bounds x hx.2).2
  have hcρ : c x < ρ := lt_min (by linarith) (by linarith)
  have hρ2 : ρ < 2 := (min_le_right _ _).trans_lt (by linarith)
  have hρc : ρ ≤ (101 / 100 : ℝ) * c x := min_le_left _ _
  have hρ : 0 < ρ := hc.trans hcρ
  have happrox := d.hausdorffEDist_range_limitMap_inter_ball_le hF hsmall hx hcρ hρ2
  have hε : 0 ≤ K * (δ : ℝ) * ρ := mul_nonneg hKδ hρ.le
  have hmargin : K * (δ : ℝ) * ρ < s / 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hρc hKδ
    have h₂ := mul_le_mul_of_nonneg_right hbudget
      (by positivity : 0 ≤ (101 / 100 : ℝ) * c x)
    nlinarith only [h₁, h₂, hslo, hc]
  have hclip := (L x ρ).convex.hausdorffEDist_inter_ball_le_of_approximation
    hx.1 (hshi.trans hcρ.le) hε hmargin happrox
  apply hclip.trans
  apply ENNReal.ofReal_le_ofReal
  change 4 * (K * (δ : ℝ) * ρ) ≤ 404 * K * (δ : ℝ) * s
  have hρs : ρ ≤ 101 * s := by linarith only [hρc, hslo]
  have h := mul_le_mul_of_nonneg_left hρs hKδ
  nlinarith only [h]

end Reifenberg.CutoffData

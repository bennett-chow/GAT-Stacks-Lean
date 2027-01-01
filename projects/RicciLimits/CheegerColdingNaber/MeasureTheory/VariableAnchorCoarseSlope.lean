/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.LocalAnchorCoarseSlope
import CheegerColdingNaber.MeasureTheory.MeasurableAnchorBound
import Mathlib.Data.Rat.Encodable

/-! Almost-everywhere coarse slopes retain the variable anchor coefficient. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory

/-- Pointwise local anchor bounds with an arbitrary nonnegative slope
function imply almost-everywhere eventual coarse pair bounds using that
same slope plus any positive tolerance. No continuity, measurability or
uniform local radius of the slope function is assumed. -/
theorem ae_eventually_coarse_slope_of_variable_local_anchors
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {F : X → ℝ} {A ξ χ : ℝ≥0}
    (hF : LipschitzWith A F) (hξ : 0 < ξ) (hχ : 0 < χ)
    {G : Set X} (hG : MeasurableSet G) (K : X → ℝ)
    (hK : ∀ x ∈ G, 0 ≤ K x)
    (hlocal : ∀ x ∈ G, ∃ r : ℝ, 0 < r ∧
      ∀ y, dist x y < r → |F x - F y| ≤ K x * dist x y) :
    ∀ᵐ z ∂μ.restrict G, ∀ᶠ R in 𝓝[>] (0 : ℝ),
      ∀ x ∈ closedBall z R, ∀ y ∈ closedBall z R, (ξ : ℝ) * R < dist x y →
        |F x - F y| ≤ (K z + χ) * dist x y := by
  let L (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal
  let B (q : ℚ) : Set X := {x | ∃ r : ℝ, 0 < r ∧
    ∀ y, dist x y < r → |F x - F y| ≤ (L q : ℝ) * dist x y}
  have hB (q : ℚ) : MeasurableSet (B q) :=
    measurableSet_exists_local_anchor_bound hF.continuous (L q)
  have hhalf : 0 < χ / 2 := div_pos hχ (by norm_num)
  have hcoarse (q : ℚ) := ae_eventually_coarse_slope_of_local_anchors
    μ hF hξ hhalf (hB q) (fun _ hx => hx)
  have hall : ∀ᵐ z ∂μ, ∀ q : ℚ, z ∈ B q →
      ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ x ∈ closedBall z R,
        ∀ y ∈ closedBall z R, (ξ : ℝ) * R < dist x y →
          |F x - F y| ≤ ((L q : ℝ) + χ / 2) * dist x y := by
    apply ae_all_iff.mpr
    intro q
    simpa only [NNReal.coe_div, NNReal.coe_ofNat] using
      (ae_restrict_iff' (hB q)).mp (hcoarse q)
  apply (ae_restrict_iff' hG).mpr
  filter_upwards [hall] with z hz hzg
  have hχreal : (0 : ℝ) < χ := hχ
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (show K z < K z + (χ : ℝ) / 2 by linarith)
  have hqpos : (0 : ℝ) < q := (hK z hzg).trans_lt hqlo
  have hL : (L q : ℝ) = q := Real.coe_toNNReal _ hqpos.le
  obtain ⟨r, hr, hzr⟩ := hlocal z hzg
  have hzb : z ∈ B q := ⟨r, hr, fun y hy => (hzr y hy).trans
    (mul_le_mul_of_nonneg_right (by rw [hL]; exact hqlo.le) dist_nonneg)⟩
  filter_upwards [hz q hzb] with R hR
  intro x hx y hy hxy
  exact (hR x hx y hy hxy).trans (mul_le_mul_of_nonneg_right
    (by rw [hL]; linarith) dist_nonneg)
end MeasureTheory

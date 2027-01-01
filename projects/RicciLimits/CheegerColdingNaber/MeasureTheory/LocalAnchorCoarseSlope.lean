/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.DensityCoarseSlope
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Constructing uniform anchor scales outside a small-measure exceptional set. -/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ENNReal NNReal
namespace MeasureTheory

/-- Pointwise anchor radii suffice for almost-everywhere eventual coarse
pair bounds; a common radius on the entire set is unnecessary. -/
theorem ae_eventually_coarse_slope_of_local_anchors
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {F : X → ℝ} {A K ξ χ : ℝ≥0}
    (hF : LipschitzWith A F) (hξ : 0 < ξ) (hχ : 0 < χ)
    {G : Set X} (hG : MeasurableSet G)
    (hlocal : ∀ x ∈ G, ∃ r : ℝ, 0 < r ∧
      ∀ y, dist x y < r → |F x - F y| ≤ (K : ℝ) * dist x y) :
    ∀ᵐ z ∂μ.restrict G, ∀ᶠ R in 𝓝[>] (0 : ℝ),
      ∀ x ∈ closedBall z R, ∀ y ∈ closedBall z R, (ξ : ℝ) * R < dist x y →
        |F x - F y| ≤ ((K : ℝ) + χ) * dist x y := by
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := by dsimp only [a]; positivity
  have hazero : Tendsto a atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  let B (n : ℕ) := {x : X | ∀ y, dist x y < a n → |F x - F y| ≤ (K : ℝ) * dist x y}
  have hB (n : ℕ) : IsClosed (B n) := by
    have heq : B n = ⋂ y : X, {x : X | a n ≤ dist x y} ∪
        {x : X | |F x - F y| ≤ (K : ℝ) * dist x y} := by
      ext x
      simp only [B, mem_iInter, mem_union, mem_ofPred_eq]
      exact forall_congr' fun y => by
        simpa only [not_lt] using (imp_iff_not_or (a := dist x y < a n)
          (b := |F x - F y| ≤ (K : ℝ) * dist x y))
    rw [heq]
    apply isClosed_iInter
    intro y
    exact (isClosed_le continuous_const (continuous_id.dist continuous_const)).union
      (isClosed_le ((hF.continuous.sub continuous_const).abs)
        (continuous_const.mul (continuous_id.dist continuous_const)))
  have hcoarse (n : ℕ) := ae_eventually_coarse_slope_of_anchor_bounds
    μ hF hξ hχ (G ∩ B n) (div_pos (ha n) (by norm_num : (0 : ℝ) < 2))
    (fun w hw y hy => hw.2 y (hy.trans_lt (by linarith [ha n])))
  have hall : ∀ᵐ z ∂μ, ∀ n, z ∈ G ∩ B n →
      ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ x ∈ closedBall z R,
        ∀ y ∈ closedBall z R, (ξ : ℝ) * R < dist x y →
          |F x - F y| ≤ ((K : ℝ) + χ) * dist x y :=
    ae_all_iff.mpr (fun n => (ae_restrict_iff' (hG.inter (hB n).measurableSet)).mp
      (hcoarse n))
  apply (ae_restrict_iff' hG).mpr
  filter_upwards [hall] with z hz hzg
  obtain ⟨r, hr, hzr⟩ := hlocal z hzg
  obtain ⟨n, hn⟩ := (hazero.eventually (gt_mem_nhds hr)).exists
  exact hz n ⟨hzg, fun y hy => hzr y (hy.trans hn)⟩
end MeasureTheory

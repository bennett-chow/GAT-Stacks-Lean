/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Truncated stopping radii and strict witnesses
The inserted cap is a fallback value, not a declared good radius. A radially
increasing predicate supplies witnesses only strictly above the infimum.
-/
open Set Metric
open scoped NNReal
noncomputable section

namespace Metric
variable {X : Type*} [PseudoMetricSpace X]

/-- The infimum of witness radii, truncated by an explicit fallback cap. -/
def truncatedWitnessRadius (τ : ℝ≥0) (R : ℝ) (Good : X → ℝ → Prop) (x : X) : ℝ :=
  sInf (insert R {r : ℝ | 0 < r ∧ r ≤ R ∧
    ∃ z, dist z x < (τ : ℝ) * r ∧ Good z r})

private theorem witnessRadii_bddBelow (τ : ℝ≥0) {R : ℝ} (hR : 0 ≤ R)
    (Good : X → ℝ → Prop) (x : X) :
    BddBelow (insert R {r : ℝ | 0 < r ∧ r ≤ R ∧
      ∃ z, dist z x < (τ : ℝ) * r ∧ Good z r}) := by
  refine ⟨0, ?_⟩
  intro r hr
  rcases hr with rfl | hr
  · exact hR
  · exact hr.1.le

/-- The inserted cap handles empty witness sets as well as nonattained infima. -/
theorem truncatedWitnessRadius_mem_Icc (τ : ℝ≥0) {R : ℝ} (hR : 0 ≤ R)
    (Good : X → ℝ → Prop) (x : X) :
    truncatedWitnessRadius τ R Good x ∈ Icc 0 R := by
  constructor
  · exact le_csInf (insert_nonempty R _) (fun r hr => by
      rcases hr with rfl | hr
      · exact hR
      · exact hr.1.le)
  · exact csInf_le (witnessRadii_bddBelow τ hR Good x) (mem_insert R _)

/-- Strictly above the threshold, the same open center ball contains a genuine
witness at the requested radius. No compactness or closedness is assumed. -/
theorem exists_witness_of_truncatedWitnessRadius_lt
    (τ : ℝ≥0) (R : ℝ) (Good : X → ℝ → Prop)
    (hmono : ∀ z, MonotoneOn (Good z) (Ioc 0 R))
    {x : X} {r : ℝ} (hcr : truncatedWitnessRadius τ R Good x < r) (hrR : r ≤ R) :
    ∃ z, dist z x < (τ : ℝ) * r ∧ Good z r := by
  obtain ⟨q, hq, hqr⟩ := exists_lt_of_csInf_lt (insert_nonempty R _) hcr
  rcases hq with rfl | ⟨hq0, hqR, z, hz, hgood⟩
  · exact False.elim (hqr.not_ge hrR)
  · exact ⟨z, hz.trans_le (mul_le_mul_of_nonneg_left hqr.le τ.coe_nonneg),
      hmono z ⟨hq0, hqR⟩ ⟨hq0.trans hqr, hrR⟩ hqr.le hgood⟩

/-- Moving the center by distance d enlarges a witness radius by at most d/τ.
Truncation absorbs enlargements beyond the cap. -/
theorem lipschitzWith_truncatedWitnessRadius
    (τ : ℝ≥0) (hτ : 0 < τ) {R : ℝ} (hR : 0 ≤ R)
    (Good : X → ℝ → Prop)
    (hmono : ∀ z, MonotoneOn (Good z) (Ioc 0 R)) :
    LipschitzWith τ⁻¹ (truncatedWitnessRadius τ R Good) := by
  have hτreal : 0 < (τ : ℝ) := hτ
  apply LipschitzWith.of_le_add_mul τ⁻¹
  intro x y
  have hstep : ∀ r ∈ insert R {r : ℝ | 0 < r ∧ r ≤ R ∧
        ∃ z, dist z y < (τ : ℝ) * r ∧ Good z r},
      truncatedWitnessRadius τ R Good x ≤ r + (τ : ℝ)⁻¹ * dist x y := by
    intro r hr
    rcases hr with rfl | ⟨hr0, hrR, z, hz, hgood⟩
    · exact (truncatedWitnessRadius_mem_Icc τ hR Good x).2.trans
        (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr τ.coe_nonneg) dist_nonneg))
    · by_cases hcap : R ≤ r + (τ : ℝ)⁻¹ * dist x y
      · exact (truncatedWitnessRadius_mem_Icc τ hR Good x).2.trans hcap
      · have hrd : r ≤ r + (τ : ℝ)⁻¹ * dist x y :=
          le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr τ.coe_nonneg) dist_nonneg)
        have hrnew : 0 < r + (τ : ℝ)⁻¹ * dist x y := hr0.trans_le hrd
        have hnewR : r + (τ : ℝ)⁻¹ * dist x y ≤ R := (lt_of_not_ge hcap).le
        apply csInf_le (witnessRadii_bddBelow τ hR Good x)
        apply mem_insert_of_mem
        refine ⟨hrnew, hnewR, z, ?_, hmono z ⟨hr0, hrR⟩ ⟨hrnew, hnewR⟩ hrd hgood⟩
        calc
          dist z x ≤ dist z y + dist y x := dist_triangle z y x
          _ < (τ : ℝ) * r + dist x y := by rw [dist_comm y x]; linarith only [hz]
          _ = (τ : ℝ) * (r + (τ : ℝ)⁻¹ * dist x y) := by
            rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hτreal.ne', one_mul]
  have hlow : truncatedWitnessRadius τ R Good x - (τ : ℝ)⁻¹ * dist x y ≤
      truncatedWitnessRadius τ R Good y := by
    apply le_csInf (insert_nonempty R _)
    intro r hr
    exact (sub_le_iff_le_add).mpr (hstep r hr)
  simpa only [NNReal.coe_inv] using (sub_le_iff_le_add).mp hlow

end Metric

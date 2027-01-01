/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! Scalar coordinates transported through actual approximate isometries. -/
noncomputable section
open Set Metric
open scoped NNReal

/-- A scalar Lipschitz function transported by a map with additive distance
distortion has an actual global Lipschitz approximation with controlled error.
No injectivity, compactness, measurability or density of the map is assumed. -/
theorem LipschitzWith.exists_extension_of_distortion
    {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z] [Nonempty X]
    {u : X → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    (F : X → Z) {δ : ℝ}
    (hF : ∀ x y, |dist (F x) (F y) - dist x y| ≤ δ) :
    ∃ v : Z → ℝ, LipschitzWith K v ∧ ∀ x, |v (F x) - u x| ≤ K * δ := by
  let v : Z → ℝ := fun z => ⨅ x : X, u x + K * dist z (F x)
  have hcoarse (x y : X) : u x ≤ u y + K * dist (F x) (F y) + K * δ := by
    have hu' := hu.le_add_mul x y
    have hd := (abs_le.mp (hF x y)).1
    have hm := mul_le_mul_of_nonneg_left (show dist x y ≤ dist (F x) (F y) + δ by linarith)
      K.coe_nonneg
    linarith
  have hbounded (z : Z) : BddBelow (range fun x : X => u x + K * dist z (F x)) := by
    obtain ⟨a⟩ := (inferInstance : Nonempty X)
    refine ⟨u a - K * dist z (F a) - K * δ, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hc := hcoarse a x
    have htri := dist_triangle (F a) z (F x)
    rw [dist_comm (F a) z] at htri
    have ht := mul_le_mul_of_nonneg_left htri K.coe_nonneg
    nlinarith
  have hv : LipschitzWith K v := by
    apply LipschitzWith.of_le_add_mul K
    intro x y
    rw [← sub_le_iff_le_add]
    apply le_ciInf
    intro z
    rw [sub_le_iff_le_add]
    calc
      v x ≤ u z + K * dist x (F z) := ciInf_le (hbounded x) z
      _ ≤ u z + K * dist y (F z) + K * dist x y := by
        have ht := mul_le_mul_of_nonneg_left (dist_triangle x y (F z)) K.coe_nonneg
        nlinarith
  refine ⟨v, hv, ?_⟩
  intro x
  have hupper : v (F x) ≤ u x := by
    simpa only [dist_self, mul_zero, add_zero] using ciInf_le (hbounded (F x)) x
  have hlower : u x - K * δ ≤ v (F x) := by
    apply le_ciInf
    intro y
    have hh := hcoarse x y
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

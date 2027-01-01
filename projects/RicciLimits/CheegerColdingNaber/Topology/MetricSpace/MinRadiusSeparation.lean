/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! The explicit scale-ratio loss converting minimum-radius separation. -/
noncomputable section
open Set Metric

/-- A common scale-ratio bound converts separation by the smaller radius
into separation by the sum, with the explicit factor beta/2. This is the
conversion required from Cheeger1999 (6.17) and (6.33), without assuming the
stronger fixed coefficient printed in (6.31). -/
theorem Metric.separation_sum_of_min_radius
    {X ι : Type*} [PseudoMetricSpace X] (T : ι → Set X) (a : ι → ℝ)
    {c β R : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (hlower : ∀ j, β * R ≤ a j) (hupper : ∀ j, a j ≤ R)
    (hsep : ∀ j k, j ≠ k → ∀ x ∈ T j, ∀ y ∈ T k,
      c * min (a j) (a k) ≤ dist x y) :
    ∀ j k, j ≠ k → ∀ x ∈ T j, ∀ y ∈ T k,
      (c * β / 2) * (a j + a k) ≤ dist x y := by
  intro j k hjk x hx y hy
  apply le_trans _ (hsep j k hjk x hx y hy)
  have hmin : β * R ≤ min (a j) (a k) := le_min (hlower j) (hlower k)
  have hsum : a j + a k ≤ 2 * R := by linarith [hupper j, hupper k]
  have hh := mul_le_mul_of_nonneg_left hsum hβ
  have hh' := mul_le_mul_of_nonneg_left hmin hc
  have hh'' := mul_le_mul_of_nonneg_left hh hc
  nlinarith

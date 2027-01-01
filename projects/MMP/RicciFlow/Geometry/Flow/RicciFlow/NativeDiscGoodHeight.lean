/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscDivisorSize

/-! # Good projection height and the original barrier -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Keep the lower estimate on the whole positive sheet.
Only use the lower bound on the projection weight for the
upper estimate at a selected point. -/
def nativeDiscGoodHeightContract : Prop :=
  ∀ (C V b B κ δ : ℝ), 0 ≤ C → 0 ≤ V → 0 ≤ b → 0 ≤ B → 0 < κ →
    δ ∈ Ioc (0 : ℝ) 1 →
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (φ l q R t : ℝ), |φ| ≤ C → l ≤ 0 →
      0 < q → R ∈ Ioc (0 : ℝ) 1 → t ∈ Icc 0 b →
      let L := 1 - Real.log R
      let u := φ - (l + κ * Real.log q) + (1 + C + V * t)
      1 - κ * Real.log q ≤ u ∧ (δ * R ≤ q → -B * L ≤ l → u ≤ H * L)

/-- Absorb the clock bound and the good projection loss
into the coefficient of the original height, which is at
least one. The lower estimate requires neither good bound. -/
theorem native_disc_good_height : nativeDiscGoodHeightContract := by
  intro C V b B κ δ hC hV hb hB hk hd
  let A := 1 + 2 * C + V * b - κ * Real.log δ
  have ha : 0 ≤ A := by
    unfold A
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hk.le
      (Real.log_nonpos hd.1.le hd.2)).trans (by positivity))
  refine ⟨A + (B + κ), by positivity, ?_⟩
  intro φ l q R t hφ hl _ hr ht L u
  constructor
  · unfold u
    linarith only [(abs_le.mp hφ).1, hl, mul_nonneg hV ht.1]
  intro hq hp
  have hlog := Real.log_le_log (mul_pos hd.1 hr.1) hq
  rw [Real.log_mul hd.1.ne' hr.1.ne'] at hlog
  have hL : 1 ≤ L := by unfold L; linarith only [Real.log_nonpos hr.1.le hr.2]
  have h₁ := mul_le_mul_of_nonneg_left hlog hk.le
  have h₂ := mul_le_mul_of_nonneg_left ht.2 hV
  have h₃ : u ≤ A + (B + κ) * L := by
    unfold A u
    unfold L at hp ⊢
    linarith only [(abs_le.mp hφ).2, h₁, h₂, hp, hk]
  rw [add_mul]
  exact h₃.trans (add_le_add (le_mul_of_one_le_right ha hL) le_rfl)

end DifferentialGeometry.PDE.RicciFlow
end

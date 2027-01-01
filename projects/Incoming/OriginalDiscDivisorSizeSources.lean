/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscDivisorSize
import OriginalDiscVolumeSpeedSources

/-! # Two determinant estimates from the physical speed -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The upper determinant bound holds on the whole positive
sheet. The lower bound uses only the original divisor height,
independently of the selected projection. -/
def nativeDiscDivisorRatioContract : Prop :=
  ∀ {ι : Type*} [Fintype ι] (r a : ι → ℝ) (W K G H C R v V q κ u : ℝ),
    (∀ i, r i ∈ Ioc (0 : ℝ) 1) → (∀ i, |a i| ≤ K) →
    0 < W → |Real.log W| ≤ K → 0 < G → 0 < H → 0 < C → 0 < R →
    v = 2 * Real.log (C * Real.sqrt G / R) → |v| ≤ V →
    R / (C * Real.sqrt H) = W * ∏ i, (r i) ^ (a i) →
    0 < q → q ≤ ∏ i, r i → 0 < κ → 1 - κ * Real.log q ≤ u →
    let L := 1 - Real.log (∏ i, r i)
    Real.exp (-V) * Real.exp (-(2 * K) * L) * H ≤ G ∧
      G ≤ Real.exp (V + 2 * K) * Real.exp (2 * K / κ * u) * H

/-- Use the physical determinant ratio with its exact square.
Only the upper bound needs conversion from the divisor height
to the perturbed barrier. -/
theorem native_disc_divisor_ratio : nativeDiscDivisorRatioContract := by
  intro ι _ r a W K G H C R v V q κ u hr ha hw hk hg hh hc hR hv hb he hq hs hκ hu L
  let F := W * ∏ i, (r i) ^ (a i)
  obtain ⟨_, _, hp, hf⟩ := native_disc_divisor_size r a W K hr ha hw hk
  change |Real.log F| ≤ K * L at hf
  have hK := (abs_nonneg _).trans hk
  have hvol := (native_disc_volume_speed G R C v hg hR hc hv).2 H hh
  have hdet : G / H = Real.exp (v + 2 * Real.log F) := by
    change R / (C * Real.sqrt H) = F at he
    change 0 < F at hp
    rw [hvol, he, Real.exp_add, two_mul, Real.exp_add, Real.exp_log hp, sq]
  have hL : L ≤ 1 + u / κ := by
    have hl := Real.log_le_log hq hs
    unfold L
    rw [sub_eq_add_neg]
    exact add_le_add le_rfl ((neg_le_neg hl).trans ((le_div_iff₀ hκ).mpr
      (by linarith only [hu])))
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hb
  obtain ⟨hf₁, hf₂⟩ := abs_le.mp hf
  constructor
  · rw [← le_div_iff₀ hh, hdet, ← Real.exp_add, Real.exp_le_exp]
    linarith only [hv₁, hf₁]
  · rw [← div_le_iff₀ hh, hdet, ← Real.exp_add, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left hL hK
    rw [mul_add, mul_one, ← mul_div_assoc] at h
    rw [div_mul_eq_mul_div, mul_assoc, mul_div_assoc]
    linarith only [hv₂, hf₂, h]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_divisor_ratio))

end DifferentialGeometry.PDE.RicciFlow
end

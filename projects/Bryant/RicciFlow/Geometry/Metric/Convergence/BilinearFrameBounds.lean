/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Pullback quadratic bounds for smoothly converging coefficient fields in a fixed frame -/
noncomputable section
open Set Filter DifferentialGeometry.CheegerGromovCompactness
open scoped Topology
namespace RicciFlow.Geometry.Metric
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A fixed frame nearly orthonormal throughout a compact window stays almost
orthonormal for every stage of the convergent sequence sufficiently far out. -/
theorem eventually_frame_quadratic_bounds {U K : Set V} {g : ℕ → V → V →L[ℝ] V →L[ℝ] ℝ}
    {b : V → V →L[ℝ] V →L[ℝ] ℝ} (hc : MapCInfConvergenceOnCompacts U g b)
    (hK : IsCompact K) (hKU : K ⊆ U) (L : V →L[ℝ] V)
    {β : ℝ} (hβ : β ∈ Ioo 0 1)
    (hmodel : ∀ y ∈ K, ∀ v : V, (1 - β/8) * ‖v‖^2 ≤ b y (L v) (L v) ∧
      b y (L v) (L v) ≤ (1 + β/8) * ‖v‖^2) :
    ∀ᶠ n in atTop, ∀ y ∈ K, ∀ v : V, ‖v‖^2 ≤ (1+β) * g n y (L v) (L v) ∧
      g n y (L v) (L v) ≤ (1+β) * ‖v‖^2 := by
  let M := ‖L‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have he : 0 < (β/8)/M^2 := div_pos (div_pos hβ.1 (by norm_num)) (sq_pos_of_pos hM)
  obtain ⟨N,hN⟩ := hc K hK hKU 0 _ he
  filter_upwards [eventually_ge_atTop N] with n hn y hy v
  have hh := hN n hn 0 le_rfl y hy
  rw [mapDerivNorm, norm_iteratedFDeriv_zero] at hh
  have hv : ‖L v‖ ≤ M*‖v‖ := (L.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg v))
  have hd := ((g n y - b y).le_opNorm₂ (L v) (L v)).trans
    (mul_le_mul (mul_le_mul hh hv (norm_nonneg _) he.le) hv
      (norm_nonneg _) (mul_nonneg he.le (by positivity)))
  change |g n y (L v) (L v) - b y (L v) (L v)| ≤ _ at hd
  rw [show (β/8)/M^2*(M*‖v‖)*(M*‖v‖) = (β/8)*‖v‖^2 by field_simp] at hd
  have H := hmodel y hy v
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  have hlow : (1-β/4)*‖v‖^2 ≤ g n y (L v) (L v) := by linarith [H.1]
  have hhigh : g n y (L v) (L v) ≤ (1+β/4)*‖v‖^2 := by linarith [H.2]
  constructor
  · have hcoef : 1 ≤ (1+β)*(1-β/4) := by nlinarith [mul_nonneg hβ.1.le (sub_nonneg.mpr hβ.2.le)]
    calc ‖v‖^2 ≤ ((1+β)*(1-β/4))*‖v‖^2 := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖v‖)
         _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlow (by linarith [hβ.1])
  · exact hhigh.trans (mul_le_mul_of_nonneg_right (by linarith [hβ.1]) (sq_nonneg ‖v‖))
end RicciFlow.Geometry.Metric

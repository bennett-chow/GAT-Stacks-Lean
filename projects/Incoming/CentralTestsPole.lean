/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing comparison.
-/
import RicciFlow.Analysis.Elliptic.EndpointPole

/-! # One pole for all starting classes of the central comparison

The pole is constructed in the initial class on the common open.
Use half of it at every restart, including the initial face.
-/

open Set Real Matrix MeasureTheory MeasureTheory.RegularMassChart
open scoped ContDiff MatrixOrder ComplexOrder

namespace MMPCheck

/-- The coefficients of the three semipositive forms are one half,
one half minus the time fraction and the time fraction. -/
theorem central_half_pole {G S : Type*} [TopologicalSpace G] {n : ℕ}
    {C : RegularMassChart G S n} {B : G → Matrix (Fin n) (Fin n) ℂ}
    {T : ℝ} {ℓ : G → ℝ} (ht : 0 < T)
    (initial : ∀ x, (C.background x).PosSemidef)
    (last : ∀ x, ((C.atTime B (2 * T)).background x).PosSemidef)
    (pole : C.IsChartPole ℓ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (C.atTime B s).IsChartPole (fun y => 1 / 2 * ℓ y) := by
  have h : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨continuous_const.mul pole.continuous, fun x => mul_nonpos_of_nonneg_of_nonpos h.le
    (pole.nonpos x), ?_, fun x => contDiffAt_const.mul (pole.smooth x), ?_⟩
  · intro r
    simpa only [div_le_iff₀' h] using pole.compact (r / (1 / 2))
  intro x
  have scale :
      chartLevi ((fun y => 1 / 2 * ℓ y) ∘ C.chart x) realAxis imagAxis =
        ((1 : ℝ) / 2) • chartLevi (ℓ ∘ C.chart x) realAxis imagAxis := by
    simpa [Function.comp_def] using
      chartLevi_mix (pole.smooth x) (pole.smooth x) (1 / 2) 0 realAxis imagAxis
  have pos : 0 < 2 * T := by positivity
  have hi : s / (2 * T) ≤ 1 / 2 := by
    rw [div_le_iff₀ pos]
    linarith only [hs.2]
  have decomp :
      (C.atTime B s).spatialMatrix (fun y => 1 / 2 * ℓ y) x =
        ((1 : ℝ) / 2) • C.spatialMatrix ℓ x +
        (1 / 2 - s / (2 * T)) • C.background x +
        (s / (2 * T)) • (C.atTime B (2 * T)).background x := by
    simp only [spatialMatrix, scale, atTime]
    simp only [smul_add, smul_smul, div_mul_cancel₀ _ pos.ne']
    module
  rw [decomp]
  exact (((pole.positive x).smul h.le).add ((initial x).smul (sub_nonneg.mpr hi))).add
    ((last x).smul (div_nonneg hs.1 pos.le))

end MMPCheck

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.ShiftedHeatComparison

/-! # The common cap for the longitudinal endpoint and interior bands -/

noncomputable section
open MeasureTheory Set
namespace DifferentialGeometry.PDE.RicciFlow
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A cap independent of the offset and the index for a fixed length. -/
def shiftedProfileContract (μ : ℝ → Measure Ω) (X : Ω → ℝ) (j L : ℝ) : Prop :=
  shiftedRowInputs μ j (fun x => j * X x) → j ≤ L →
  ∀ (Z : Ω → ℝ) (N : ℝ), Measurable Z → 0 ≤ N →
    (∀ x, 0 ≤ Z x) → (∀ x, Z x ≤ N) →
    let C := Real.exp (L ^ 2 / 4 + 3 * L)
    let E := fun x => Real.exp (j * X x / 2 - j ^ 2 / 4)
    let cost := 2 * (∫ x, Z x ∂μ 1) + N * C * (j * (j - ∫ x, X x ∂μ 1))
    (∫ x, min (E x) C * Z x ∂μ 0) ≤ cost ∧
    ((∀ x, j + 6 < X x → Z x = 0) → (∫ x, E x * Z x ∂μ 0) ≤ cost)

/-- On each band the cap is inactive. Outside it the observable can vanish. -/
theorem shifted_heat_profile (μ : ℝ → Measure Ω) (X : Ω → ℝ) (j L : ℝ) :
    shiftedProfileContract μ X j L := by
  intro h hjL Z N hz hn hz₀ hz₁ C E cost
  have hj := h.1
  have hL := hj.trans hjL
  have hc : 1 ≤ C := Real.one_le_exp (by positivity)
  have hmain := (shifted_heat_comparison μ j _ h Z N C hz hn hc hz₀ hz₁).2
  rw [integral_const_mul, show j ^ 2 - j * (∫ x, X x ∂μ 1) =
    j * (j - ∫ x, X x ∂μ 1) by ring] at hmain
  have hcap : (∫ x, min (E x) C * Z x ∂μ 0) ≤ cost := hmain
  refine ⟨hcap, ?_⟩
  intro hs
  have he : (fun x => E x * Z x) = fun x => min (E x) C * Z x := by
    funext x
    rcases le_or_gt (X x) (j + 6) with hx | hx
    · have heb : E x ≤ C := by
        apply Real.exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_left hx hj, hjL, pow_le_pow_left₀ hj hjL 2]
      rw [min_eq_left heb]
    · rw [hs x hx, mul_zero, mul_zero]
  rw [he]
  exact hcap

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  shifted_heat_profile))

end DifferentialGeometry.PDE.RicciFlow
end

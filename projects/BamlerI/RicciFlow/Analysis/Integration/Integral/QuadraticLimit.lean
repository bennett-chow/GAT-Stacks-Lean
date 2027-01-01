/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Integral.SqrtProduct

/-! # Weighted quadratic energies under strong square-integral convergence -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace RicciFlow.Analysis.Integration.Integral
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Strong weighted square-integral convergence preserves the actual quadratic
energies. Integrability of every approximant energy is part of the conclusion. -/
theorem integral_weighted_sq_tendsto
    {v : ℕ → X → ℝ} {u w : X → ℝ}
    (hw : AEStronglyMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hu : AEStronglyMeasurable u μ) (hv : ∀ j, AEStronglyMeasurable (v j) μ)
    (hui : Integrable (fun x => w x * u x ^ 2) μ)
    (hei : ∀ j, Integrable (fun x => w x * (v j x - u x) ^ 2) μ)
    (hel : Tendsto (fun j => ∫ x, w x * (v j x - u x) ^ 2 ∂μ) atTop (𝓝 0)) :
    (∀ j, Integrable (fun x => w x * v j x ^ 2) μ) ∧
      Tendsto (fun j => ∫ x, w x * v j x ^ 2 ∂μ) atTop
        (𝓝 (∫ x, w x * u x ^ 2 ∂μ)) := by
  let C : ℕ → X → ℝ := fun j x => w x * u x * (v j x - u x)
  have hc (j : ℕ) := integrable_and_abs_integral_le_of_sq_le_mul (c := C j) hui (hei j)
    (hw0.mono fun x hx => mul_nonneg hx (sq_nonneg _))
    (hw0.mono fun x hx => mul_nonneg hx (sq_nonneg _))
    ((hw.mul hu).mul ((hv j).sub hu))
    (Eventually.of_forall fun x => by
      change (w x * u x * (v j x - u x)) ^ 2 ≤ _
      nlinarith only [sq_nonneg (w x * u x * (v j x - u x))])
  have hcl : Tendsto (fun j => ∫ x, C j x ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using (hc j).2)
    simpa only [Real.sqrt_zero, mul_zero] using
      hel.sqrt.const_mul (Real.sqrt (∫ x, w x * u x ^ 2 ∂μ))
  have hid (j : ℕ) (x : X) : w x * v j x ^ 2 =
      w x * u x ^ 2 + 2 * C j x + w x * (v j x - u x) ^ 2 := by
    dsimp only [C]
    ring
  have hi (j : ℕ) := (hui.add ((hc j).1.const_mul 2)).add (hei j)
  refine ⟨fun j => (hi j).congr (Eventually.of_forall fun x => (hid j x).symm), ?_⟩
  have ht := ((tendsto_const_nhds (x := ∫ x, w x * u x ^ 2 ∂μ)).add
    (hcl.const_mul 2)).add hel
  simp only [mul_zero, add_zero] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro j
  symm
  calc
    _ = ∫ x, w x * u x ^ 2 + 2 * C j x + w x * (v j x - u x) ^ 2 ∂μ :=
      integral_congr_ae (Eventually.of_forall (hid j))
    _ = _ := by
      rw [integral_add (f := fun x => w x * u x ^ 2 + 2 * C j x)
        (g := fun x => w x * (v j x - u x) ^ 2) (hui.add ((hc j).1.const_mul 2)) (hei j),
        integral_add (f := fun x => w x * u x ^ 2) (g := fun x => 2 * C j x)
          hui ((hc j).1.const_mul 2), integral_const_mul]

end RicciFlow.Analysis.Integration.Integral

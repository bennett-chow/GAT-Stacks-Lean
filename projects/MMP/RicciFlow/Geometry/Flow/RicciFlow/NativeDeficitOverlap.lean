/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceChord

/-! # Cancellation of chart volumes for two dominated laws -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The measure τ controls the deficit. Dominate both laws by
the smaller σ with density C/m. The pair and deficit estimates
cancel both inverse factors of m. -/
def nativeDeficitOverlapContract : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (σ τ μ ν : Measure X) [IsFiniteMeasure τ]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (m C J n L e A : ℝ) (u v : X → ℝ),
    0 < m → 0 ≤ C → 0 ≤ J → 0 ≤ n → 0 ≤ L → σ ≤ τ →
    μ ≤ ENNReal.ofReal (C / m) • σ → ν ≤ ENNReal.ofReal (C / m) • σ →
    Integrable u σ → Integrable v τ → (∀ᵐ x ∂τ, v x ≤ A) →
    Integrable (fun a : X × X => (u a.2 - u a.1) ^ 2) (σ.prod σ) →
    let d := ∫ x, |v x - A| ∂τ
    (∫ a, (u a.2 - u a.1) ^ 2 ∂σ.prod σ) ≤ 4 * (J * m) * (2 * n * d) →
    d * L ≤ J * m * e →
    |(∫ x, v x ∂ν) - ∫ x, v x ∂μ| * L ≤ C * J * e ∧
    ((∫ x, u x ∂ν) - ∫ x, u x ∂μ) ^ 2 * L ≤ 8 * n * C ^ 2 * J ^ 2 * e

/-- First enlarge only the deficit integral from σ to τ. For
the squared distance error use the product-law bound before
canceling the two factors of inverse volume. -/
theorem native_deficit_overlap : nativeDeficitOverlapContract := by
  intro X _ σ τ μ ν _ _ _ m C J n L e A u v hm hC hJ hn hL hsub hμ hν hu hv ha hi d hp hd
  have hσ := isFiniteMeasure_of_le τ hsub
  obtain ⟨ha', hb⟩ := native_chart_overlap σ μ ν (C / m) A u v (by positivity)
    hμ hν hu (hv.mono_measure hsub) (ha.filter_mono (ae_mono hsub)) hi
  have hd' : (∫ x, |v x - A| ∂σ) ≤ d :=
    integral_mono_measure hsub (ae_of_all _ fun _ => abs_nonneg _)
      (hv.sub (integrable_const A)).abs
  constructor
  · calc
      _ ≤ C / m * d * L := mul_le_mul_of_nonneg_right
        (ha'.trans (mul_le_mul_of_nonneg_left hd' (by positivity))) hL
      _ = C / m * (d * L) := mul_assoc _ _ _
      _ ≤ C / m * (J * m * e) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by field_simp
  · calc
      _ ≤ (C / m) ^ 2 * (4 * (J * m) * (2 * n * d)) * L :=
        mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg _))) hL
      _ = (C / m) ^ 2 * (8 * n * J * m) * (d * L) := by ring
      _ ≤ (C / m) ^ 2 * (8 * n * J * m) * (J * m * e) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by field_simp

end DifferentialGeometry.PDE.RicciFlow
end

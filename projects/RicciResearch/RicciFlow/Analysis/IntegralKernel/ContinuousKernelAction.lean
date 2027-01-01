/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Compact continuous kernel actions and actual Fubini interchange

Compact continuity supplies genuine product integrability before the two
integrals are exchanged. The initial input need only be continuous.
-/

set_option autoImplicit false
noncomputable section
open Set
namespace MeasureTheory
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] [MeasurableSpace X] [MeasurableSpace Y]
  [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]

/-- A continuous compact kernel action commutes with a continuous weighted
integral. The product integrability needed by Fubini follows from the inputs. -/
theorem integral_continuous_kernel_action_swap (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (k : Y → ℝ) (f : Y × X → ℝ) (φ : X → ℝ)
    (hk : Continuous k) (hf : Continuous f) (hφ : Continuous φ) :
    (∫ r, k r * (∫ y, φ y * f (r, y) ∂μ) ∂ν) =
      ∫ y, φ y * (∫ r, k r * f (r, y) ∂ν) ∂μ := by
  have hc : Continuous (fun w : Y × X => k w.1 * (φ w.2 * f w)) :=
    (hk.comp continuous_fst).mul ((hφ.comp continuous_snd).mul hf)
  have hi : Integrable (fun w : Y × X => k w.1 * (φ w.2 * f w)) (ν.prod μ) :=
    integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  calc
    _ = ∫ r, ∫ y, k r * (φ y * f (r, y)) ∂μ ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun r => (integral_const_mul _ _).symm)
    _ = ∫ y, ∫ r, k r * (φ y * f (r, y)) ∂ν ∂μ := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      change (∫ r, k r * (φ y * f (r, y)) ∂ν) =
        φ y * (∫ r, k r * f (r, y) ∂ν)
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun r => mul_left_comm _ _ _)

end MeasureTheory

/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.LinearJetComposition
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Exact endpoint and parabolic-gap coordinates -/

set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Analysis.Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Both endpoint times and spatial variables, expressed as space, earlier
time and positive gap. No norm or inner product is changed. -/
def endpointGapEquiv : ((ℝ × E) × (ℝ × E)) ≃L[ℝ] (((E × E) × ℝ) × ℝ) where
  toFun z := (((z.1.2, z.2.2), z.2.1), z.1.1 - z.2.1)
  invFun z := ((z.1.2 + z.2, z.1.1.1), (z.1.2, z.1.1.2))
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := by simp; ring
  map_smul' c z := by simp [mul_sub]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual endpoint-to-gap formula. -/
theorem endpointGapEquiv_apply (z : (ℝ × E) × (ℝ × E)) :
    endpointGapEquiv z = (((z.1.2, z.2.2), z.2.1), z.1.1 - z.2.1) := rfl

/-- A purely spatial direction has no time or gap component. -/
theorem endpointGapEquiv_spatial (v : E × E) :
    endpointGapEquiv ((0, v.1), (0, v.2)) = ((v, 0), 0) := by
  simp [endpointGapEquiv_apply]

/-- A time direction keeps its earlier component and takes the difference
of its endpoint components for the gap. -/
theorem endpointGapEquiv_temporal (w : ℝ × ℝ) :
    endpointGapEquiv ((w.1, (0 : E)), (w.2, 0)) = ((0, w.2), w.1 - w.2) := rfl

/-- Endpoint time differentiation costs at most two in each time slot. -/
theorem norm_endpoint_gap_time_le (w : ℝ × ℝ) : ‖(w.2, w.1 - w.2)‖ ≤ 2 * ‖w‖ := by
  rw [Prod.norm_def]
  apply max_le
  · exact (norm_snd_le w).trans (by nlinarith [norm_nonneg w])
  · exact (norm_sub_le _ _).trans (by nlinarith [norm_fst_le w, norm_snd_le w])

/-- The product of all temporal-slot costs has exactly the expected finite power. -/
theorem prod_norm_endpoint_gap_time_le {l : ℕ} (w : Fin l → ℝ × ℝ) :
    (∏ i, ‖((w i).2, (w i).1 - (w i).2)‖) ≤ 2 ^ l * ∏ i, ‖w i‖ := by
  calc
    _ ≤ ∏ i, (2 * ‖w i‖) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => norm_endpoint_gap_time_le (w i))
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

end RicciFlow.Analysis.Calculus

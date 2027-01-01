/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Topology.MetricSpace.PointwiseSlopeMultiplier

/-!
# The sharp pointwise product bound for actual asymptotic slopes

Expand at the evaluation point. The product of the two vanishing remainders
has zero asymptotic slope, while the constant terms retain each original
pointwise slope. Both factors are globally Lipschitz; their product need only
be locally Lipschitz.
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal NNReal
namespace Metric
variable {X : Type*} [PseudoMetricSpace X]

theorem asymptoticLipschitz_mul_le
    {f g : X → ℝ} {K L : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith L g) (x : X) :
    asymptoticLipschitz (fun y => f y * g y) x ≤
      (‖f x‖₊ : ℝ≥0∞) * asymptoticLipschitz g x +
        (‖g x‖₊ : ℝ≥0∞) * asymptoticLipschitz f x := by
  have hfshift : LipschitzWith K (fun y => f y - f x) := by
    simpa only [add_zero] using hf.sub (LipschitzWith.const (f x))
  have hgshift : LipschitzWith L (fun y => g y - g x) := by
    simpa only [add_zero] using hg.sub (LipschitzWith.const (g x))
  have hrest := asymptoticLipschitz_mul_le_of_finite hfshift x
    (asymptoticLipschitz_ne_top hgshift x)
  simp only [sub_self, nnnorm_zero, ENNReal.coe_zero, zero_mul, zero_add] at hrest
  have hscalar : LipschitzWith 1 (fun t : ℝ => t - f x) := by
    simpa only [add_zero, id_eq] using LipschitzWith.id.sub (LipschitzWith.const (f x))
  have hshift : asymptoticLipschitz (fun y => f y - f x) x ≤ asymptoticLipschitz f x := by
    simpa only [Function.comp_def, ENNReal.coe_one, one_mul] using
      asymptoticLipschitz_comp_le hscalar f x
  have ha := asymptoticLipschitz_comp_le (lipschitzWith_smul (f x)) g x
  have hb := (asymptoticLipschitz_comp_le (lipschitzWith_smul (g x))
    (fun y => f y - f x) x).trans (mul_le_mul' (le_rfl : (‖g x‖₊ : ℝ≥0∞) ≤ _) hshift)
  simp only [Function.comp_def, smul_eq_mul] at ha hb
  have hbase := (asymptoticLipschitz_add_le
    (fun y => f x * g y) (fun y => g x * (f y - f x)) x).trans (add_le_add ha hb)
  have he : (fun y => f y * g y) = fun y =>
      (f x * g y + g x * (f y - f x)) + (f y - f x) * (g y - g x) := by
    funext y
    ring
  rw [he]
  exact (asymptoticLipschitz_add_le _ _ x).trans
    ((add_le_add hbase hrest).trans_eq (add_zero _))

end Metric

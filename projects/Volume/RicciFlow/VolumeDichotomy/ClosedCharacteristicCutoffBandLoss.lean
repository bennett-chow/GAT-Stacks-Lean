/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCutoffLoss
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Cutoff loss over the full surviving portion of a fixed observation band -/
noncomputable section
open Set Filter Bundle DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]

/-- The full cutoff height at a nonsurviving point is bounded by the true
absolute directional derivative on the surviving part of the whole band.
There is no point-dependent endpoint left in this estimate, and no global
trajectory or integrability premise is introduced. -/
theorem maximal_backward_cutoff_loss_le_lintegral
    (Z : (p : M) → TangentSpace I p)
    (smooth : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (η : M → ℝ) (sη : ContMDiff I 𝓘(ℝ) ∞ η) (compact : HasCompactSupport η)
    (x : M) {a : ℝ} (ha : a ≤ 0) (bad : a ∉ maximalIntegralCurveInterval Z x) :
    ENNReal.ofReal |η x| ≤ ∫⁻ r in Icc a 0,
      (maximalIntegralCurveInterval Z x).indicator
        (fun r => ENNReal.ofReal |mvfderiv I η (maximalIntegralCurve Z x r)
          (Z (maximalIntegralCurve Z x r))|) r := by
  let γ := maximalIntegralCurve Z x
  let L (r : ℝ) := mvfderiv I η (γ r) (Z (γ r))
  obtain ⟨q, hq, alive, _, integrable, loss⟩ :=
    maximal_backward_cutoff_loss_on_surviving_subinterval Z smooth η sη compact x ha bad
  have h1 := smooth.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have zero := zero_mem_maximalIntegralCurveInterval (h1 x)
  have segment : Icc q 0 ⊆ maximalIntegralCurveInterval Z x :=
    ordConnected_maximalIntegralCurveInterval.out alive zero
  have absint : IntegrableOn (fun r => |L r|) (Ioc q 0) := integrable.abs.1
  calc
    ENNReal.ofReal |η x| ≤ ∫⁻ r in Ioc q 0, ENNReal.ofReal |L r| := by
      rw [← ofReal_integral_eq_lintegral_ofReal absint (Eventually.of_forall fun _ => abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [intervalIntegral.integral_of_le hq.2] using loss
    _ = ∫⁻ r in Ioc q 0, (maximalIntegralCurveInterval Z x).indicator
        (fun r => ENNReal.ofReal |L r|) r := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro r hr
      rw [indicator_of_mem (segment (Ioc_subset_Icc_self hr))]
    _ ≤ ∫⁻ r in Icc a 0, (maximalIntegralCurveInterval Z x).indicator
        (fun r => ENNReal.ofReal |L r|) r :=
      lintegral_mono_set (fun r hr => ⟨hq.1.trans hr.1.le, hr.2⟩)

end RicciFlow.VolumeDichotomy

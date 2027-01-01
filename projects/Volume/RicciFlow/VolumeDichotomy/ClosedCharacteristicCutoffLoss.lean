/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCutoffEscape
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import DifferentialGeometry.Geometry.Connection.LocalFrameRegularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The actual directional cutoff cost of a nonsurviving trajectory

The exit is derived from compact support and maximality, and all one-dimensional
integrability is derived from smoothness on the surviving closed subinterval.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle DifferentialGeometry MeasureTheory
open DifferentialGeometry.Analysis.Calculus
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]

omit [FiniteDimensional ℝ E] in
/-- The ordinary scalar derivative of a smooth cutoff along the actual maximal
trajectory is its directional derivative along the original vector field. -/
theorem maximal_characteristic_cutoff_hasDerivAt
    (Z : (p : M) → TangentSpace I p)
    (smooth : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (η : M → ℝ) (sη : ContMDiff I 𝓘(ℝ) ∞ η) (x : M) {r : ℝ}
    (hr : r ∈ maximalIntegralCurveInterval Z x) :
    HasDerivAt (fun u => η (maximalIntegralCurve Z x u))
      (mvfderiv I η (maximalIntegralCurve Z x r) (Z (maximalIntegralCurve Z x r))) r := by
  have h1 := smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hd := (isMIntegralCurveOn_maximalIntegralCurve h1 r hr).hasMFDerivAt
    (isOpen_maximalIntegralCurveInterval.mem_nhds hr)
  have chain := hasDerivAt_comp_mfderiv_along I η (maximalIntegralCurve Z x) r
    (sη.mdifferentiableAt (by simp)) hd.mdifferentiableAt
  apply chain.congr_deriv
  rw [hd.mfderiv]
  change mvfderiv I η (maximalIntegralCurve Z x r)
    ((show ℝ from realTangentOne r) • Z (maximalIntegralCurve Z x r)) = _
  have unit : (show ℝ from realTangentOne r) = 1 := fromTangentSpace_realTangentOne r
  rw [unit, one_smul]

/-- A terminal point which fails to survive to the earlier face must pay its
cutoff height through the integral of the true directional cutoff derivative.
The zero-cutoff exit and integrability on that same trajectory are conclusions. -/
theorem maximal_backward_cutoff_loss_on_surviving_subinterval
    (Z : (p : M) → TangentSpace I p)
    (smooth : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (η : M → ℝ) (sη : ContMDiff I 𝓘(ℝ) ∞ η) (compact : HasCompactSupport η)
    (x : M) {a : ℝ} (ha : a ≤ 0) (bad : a ∉ maximalIntegralCurveInterval Z x) :
    let γ := maximalIntegralCurve Z x
    let L (r : ℝ) := mvfderiv I η (γ r) (Z (γ r))
    ∃ q ∈ Icc a 0, q ∈ maximalIntegralCurveInterval Z x ∧ η (γ q) = 0 ∧
      IntervalIntegrable L volume q 0 ∧ |η x| ≤ ∫ r in q..0, |L r| := by
  intro γ L
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have zero := zero_mem_maximalIntegralCurveInterval (h1 x)
  obtain ⟨q, hq, alive, exit⟩ := exists_maximal_backward_cutoff_exit Z h1 η compact x ha bad
  have segment : Icc q 0 ⊆ maximalIntegralCurveInterval Z x :=
    ordConnected_maximalIntegralCurveInterval.out alive zero
  have directional : ContMDiff I 𝓘(ℝ) ∞ (fun y => mvfderiv I η y (Z y)) :=
    fun y => mvfderiv_apply_contMDiffAt_of_section sη.contMDiffAt smooth.contMDiffAt
  have cont : ContinuousOn L (Icc q 0) :=
    directional.continuous.comp_continuousOn
      ((isMIntegralCurveOn_maximalIntegralCurve h1).continuousOn.mono segment)
  have integrable : IntervalIntegrable L volume q 0 := cont.intervalIntegrable_of_Icc hq.2
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => η (γ r)) (f' := L)
    (fun r hr => maximal_characteristic_cutoff_hasDerivAt Z smooth η sη x
      (segment ((uIcc_of_le hq.2) ▸ hr))) integrable
  have initial : γ 0 = x := maximalIntegralCurve_zero zero
  rw [initial, exit, sub_zero] at ftc
  refine ⟨q, hq, alive, exit, integrable, ?_⟩
  rw [← ftc, ← Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_integral_norm (f := L) hq.2)

end RicciFlow.VolumeDichotomy

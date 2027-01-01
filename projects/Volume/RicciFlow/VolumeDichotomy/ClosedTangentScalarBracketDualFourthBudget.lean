/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualHessianBudget
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualGradientInterpolationTime

/-! # The fourth-gradient budget for the literal original adjoint dual

Its own Hessian cost is absorbed against the actual source tensor error.
The remaining inputs are true terminal amplitude/C1 caps and the original
distinguished potential's fourth moment; no dual derivative budget is assumed.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

private theorem fourth_budget_absorption {a b C D F X Y : ℝ}
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hY : 0 ≤ Y)
    (henergy : 2 * X ≤ C + 4 * Real.sqrt D * Real.sqrt Y)
    (hinterpolation : Y ≤ a * X + b * F) : Y ≤ a*C+4*a^2*D+2*b*F := by
  have he := mul_le_mul_of_nonneg_left henergy ha
  have hsq : (2*a*Real.sqrt D)^2 = 4*a^2*D := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hD]
    ring
  have hyoung : 4*a*Real.sqrt D*Real.sqrt Y ≤ Y+4*a^2*D := by
    nlinarith only [sq_nonneg (Real.sqrt Y-2*a*Real.sqrt D),Real.sq_sqrt hY,hsq]
  nlinarith only [he,hinterpolation,hyoung]

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The literal same-kernel dual has a derived spacetime fourth-gradient
budget. It involves only its true terminal data and the same original
distinguished potential/tensor moments. Integrability is part of the result. -/
theorem closedTangent_doob_dual_fourth_gradient_energy_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T A C : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hcd : c < d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc c d ⊆ J.carrier) (hflow : Ioo c d ⊆ J.regular)
    (p : M) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hamp : ∀ x, |ψ x| ≤ A)
    (hterminal : ∀ x, normGradSqFun (S.base.metric d) ψ x ≤ C) :
    let g := S.base.metric
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let v := closedTangentDoobDualTest g K T p d ψ
    let Y (r : ℝ) := ∫ x, (normGradSqFun (g r) (v r) x)^2 ∂ν r
    let D (r : ℝ) := ∫ x, kernelSolitonDefectSq g K r T p x ∂ν r
    let F (r : ℝ) := ∫ x,
      (normGradSqFun (g r) (kernelPotential g K r T p) x)^2 ∂ν r
    let α := 8*((Module.finrank ℝ E:ℝ)+4)*A^2
    let β := 4*A^4
    IntervalIntegrable Y volume c d ∧ IntervalIntegrable D volume c d ∧
      IntervalIntegrable F volume c d ∧
      (∫ r in c..d, Y r) ≤ α*C+4*α^2*(∫ r in c..d, D r)+2*β*(∫ r in c..d, F r) := by
  intro g ν v Y D F α β
  have hv := closedTangent_doob_dual_joint_smooth hK hg hac hcd hdT hTb p hψ
  have hb (r : ℝ) (hr : r ∈ Icc c d) (x : M) : |v r x| ≤ A :=
    closedTangent_doob_dual_abs_le hK (hac.trans hr.1) hr.2 hdT hTb p hψ.continuous hamp x
  have hi := closedTangent_bounded_test_fourth_gradient_time_le S hS hg hK hac hcd hdT
    hTb hcarrier p v hv hb
  have he := closedTangent_doob_dual_hessian_energy_le S hS hg hK hac hcd hdT hTb
    hcarrier hflow p hψ hterminal
  refine ⟨hi.1,he.2.2.1,hi.2.2.1,?_⟩
  apply fourth_budget_absorption (by dsimp only [α]; positivity)
  · exact intervalIntegral.integral_nonneg_of_forall hcd.le
      (fun r => integral_nonneg (fun x => kernelSolitonDefectSq_nonneg _ _ _ _ _ _))
  · exact intervalIntegral.integral_nonneg_of_forall hcd.le
      (fun r => integral_nonneg (fun x => sq_nonneg _))
  · exact he.2.2.2
  · exact hi.2.2.2

end RicciFlow.VolumeDichotomy

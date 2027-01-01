/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualGradientCost
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualFourthBudget
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketHeatGradientBound
import RicciFlow.Bamler.Entropy.PointedScalarSolitonRegularity

/-! # The derived scalar-error cost of the actual adjoint multiplier gradient

The forward test gradient is propagated by its genuine heat equation.
The literal original adjoint dual supplies its terminal trace, amplitude
and derived fourth-gradient budget. No intermediate derivative budget is
given as an additional hypothesis.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator RicciFlow.Geometry.Metric.Family
open _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The additional adjoint-gradient term has a derived actual-row error
bound. Both test derivative costs come from their genuine equations and
terminal/initial data; all spacetime moments retain the original pole. -/
theorem closedTangent_scalar_defect_doob_dual_gradient_cost
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T A C₀ C₁ : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hcd : c < d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc c d ⊆ J.carrier) (hflow : Ioo c d ⊆ J.regular)
    (p : M) (W : ℝ) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hamp : ∀ x, |ψ x| ≤ A) (hterminal : ∀ x, normGradSqFun (S.base.metric d) ψ x ≤ C₁)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc c d ×ˢ univ))
    (hheat : ∀ r ∈ Ioo c d, ∀ y,
      HasDerivAt (fun t => u t y) (sliceLaplacian S.base.metric r (u r) y) r)
    (hC₀ : 0 ≤ C₀) (hinitial : ∀ x, normGradSqFun (S.base.metric c) (u c) x ≤ C₀) :
    let g := S.base.metric
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let v := closedTangentDoobDualTest g K T p d ψ
    let f (r : ℝ) := kernelPotential g K r T p
    let e (r : ℝ) (x : M) := |W-perelmanDifferentialBracket (g r) (T-r) (f r) x|
    let G (r : ℝ) (x : M) := (g r).inner x (gradientFun (g r) (v r) x)
      (gradientFun (g r) (u r) x)
    let Y (r : ℝ) := ∫ x, (normGradSqFun (g r) (v r) x)^2 ∂ν r
    let D (r : ℝ) := ∫ x, kernelSolitonDefectSq g K r T p x ∂ν r
    let F (r : ℝ) := ∫ x, (normGradSqFun (g r) (f r) x)^2 ∂ν r
    let α := 8*((Module.finrank ℝ E:ℝ)+4)*A^2
    let β := 4*A^4
    (∀ r ∈ Icc c d, Integrable (fun x => e r x*|G r x|) (ν r)) ∧
      IntegrableOn (fun r => ∫ x, e r x*|G r x| ∂ν r) (Icc c d) ∧
      IntervalIntegrable Y volume c d ∧ IntervalIntegrable D volume c d ∧
      IntervalIntegrable F volume c d ∧
      (∫ r in c..d, ∫ x, e r x*|G r x| ∂ν r) ≤
        Real.sqrt (∫ r in c..d, ∫ x, e r x ∂ν r)*
          Real.sqrt (C₀*(Real.sqrt (∫ r in c..d, ∫ x, e r x^2 ∂ν r)*
            Real.sqrt (α*C₁+4*α^2*(∫ r in c..d, D r)+2*β*(∫ r in c..d, F r)))) := by
  intro g ν v f e G Y D F α β
  let Q (r : ℝ) := normGradSqFun (g r) (v r)
  have htime : Icc c d ⊆ Icc a T := fun r hr => ⟨hac.trans hr.1,hr.2.trans hdT.le⟩
  have hsub := htime.trans (Icc_subset_Icc le_rfl hTb)
  have hm := hg.contMDiffOn.mono (prod_mono hsub Subset.rfl)
  have hloc : LocallySmoothOn g (Icc c d) :=
    (show LocallySmoothOn g (Icc a b) from hg).mono hsub
  have hv := closedTangent_doob_dual_joint_smooth hK hg hac hcd hdT hTb p hψ
  have hEc : ContinuousOn (Function.uncurry e) (Icc c d ×ˢ univ) :=
    (continuousOn_const.sub
      (kernelPotential_bracket_contMDiffOn_closed_band hK hg hac hdT hTb p).continuousOn).abs
  have hQc : ContinuousOn (Function.uncurry Q) (Icc c d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hm hv).continuousOn
  have hGc : ContinuousOn (Function.uncurry G) (Icc c d ×ˢ univ) :=
    (contMDiffOn_gradient_pairing_family g hloc hv hu).continuousOn
  have hcap (r : ℝ) (hr : r ∈ Icc c d) (x : M) : G r x^2 ≤ C₀*Q r x := by
    have hc := closedTangent_heat_test_gradient_sq_le_initial S hS hg hK hac
      (hdT.le.trans hTb) hflow u hu hheat hinitial hr x
    have cs := (g r).metric_inner_cauchy_schwarz_sq x
      (gradientFun (g r) (v r) x) (gradientFun (g r) (u r) x)
    have hb := mul_le_mul_of_nonneg_left hc (normGradSqFun_nonneg (g r) (v r) x)
    change G r x^2 ≤ Q r x*normGradSqFun (g r) (u r) x at cs
    nlinarith only [cs,hb]
  have cost := closedTangent_weighted_pairing_cost_of_square_le hK hg hac hcd.le hdT hTb p
    e Q G hEc hQc hGc (fun _ _ _ => abs_nonneg _) (fun _ _ _ => normGradSqFun_nonneg _ _ _)
    hC₀ hcap
  have budget := closedTangent_doob_dual_fourth_gradient_energy_le S hS hg hK hac hcd hdT
    hTb hcarrier hflow p hψ hamp hterminal
  refine ⟨cost.1,cost.2.1,budget.1,budget.2.1,budget.2.2.1,?_⟩
  apply cost.2.2.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ hC₀
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt budget.2.2.2) (Real.sqrt_nonneg _)

end RicciFlow.VolumeDichotomy

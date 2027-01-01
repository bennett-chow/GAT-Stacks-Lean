/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualGradientInterpolation
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketPerelmanHessianEnergy

/-! # Physical-time interpolation of the actual dual fourth-gradient cost

The spatial interpolation inequality is integrated against the same
moving conjugate probabilities. All slice and temporal integrabilities
are derived, including the original endpoint faces.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On a genuine original closed source band, every bounded smooth test
has its spacetime fourth-gradient cost controlled by the actual Hessian
cost and the original kernel potential's fourth-gradient cost. -/
theorem closedTangent_bounded_test_fourth_gradient_time_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T A : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hcd : c < d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc c d ⊆ J.carrier) (p : M) (v : ℝ → M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc c d ×ˢ univ))
    (hbound : ∀ r ∈ Icc c d, ∀ x, |v r x| ≤ A) :
    let g := S.base.metric
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let f (r : ℝ) := kernelPotential g K r T p
    let Y (r : ℝ) := ∫ x, (normGradSqFun (g r) (v r) x)^2 ∂ν r
    let X (r : ℝ) := ∫ x, normSq0S (g r) x 2 (hessTensorAt (g r) (v r) x) ∂ν r
    let F (r : ℝ) := ∫ x, (normGradSqFun (g r) (f r) x)^2 ∂ν r
    IntervalIntegrable Y volume c d ∧ IntervalIntegrable X volume c d ∧
      IntervalIntegrable F volume c d ∧
      (∫ r in c..d, Y r) ≤
        8*((Module.finrank ℝ E:ℝ)+4)*A^2*(∫ r in c..d, X r)+
          4*A^4*(∫ r in c..d, F r) := by
  intro g ν f Y X F
  have htime : Icc c d ⊆ Icc a T := fun r hr => ⟨hac.trans hr.1,hr.2.trans hdT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f)
      (Icc c d ×ˢ univ) := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono (fun r hr => ⟨hac.trans hr.1,hr.2.trans_lt hdT⟩) Subset.rfl)
  have hy := (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hm hv).continuousOn
  have hfc := (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hm hf).continuousOn
  have hYc : ContinuousOn Y (Icc c d) :=
    hK.continuousOn_conjugate_moving_integral hg (hac.trans_lt (hcd.trans hdT)) hTb p
      htime _ (hy.pow 2)
  have hFc : ContinuousOn F (Icc c d) :=
    hK.continuousOn_conjugate_moving_integral hg (hac.trans_lt (hcd.trans hdT)) hTb p
      htime _ (hfc.pow 2)
  have hXc : ContinuousOn X (Icc c d) := by
    simpa only [one_mul] using
      (closedTangent_bracket_hessian_moment_regular S hS hg hK hac hcd hdT hTb
        hcarrier p v hv (fun _ => 1) continuous_const).2
  have hYi : IntervalIntegrable Y volume c d := hYc.intervalIntegrable_of_Icc hcd.le
  have hXi : IntervalIntegrable X volume c d := hXc.intervalIntegrable_of_Icc hcd.le
  have hFi : IntervalIntegrable F volume c d := hFc.intervalIntegrable_of_Icc hcd.le
  refine ⟨hYi,hXi,hFi,?_⟩
  have hb := intervalIntegral.integral_mono_on (μ := volume) hcd.le hYi
    ((hXi.const_mul (8*((Module.finrank ℝ E:ℝ)+4)*A^2)).add (hFi.const_mul (4*A^4)))
    (fun r hr => by
      have hvr : ContMDiff I 𝓘(ℝ) ∞ (v r) := hv.comp_contMDiff
        (f := fun x : M => (r,x)) (contMDiff_const.prodMk contMDiff_id)
        (fun _ => ⟨hr,mem_univ _⟩)
      exact (closedTangent_bounded_test_fourth_gradient_le hK (hac.trans hr.1)
        (hr.2.trans_lt hdT) hTb p hvr (hbound r hr)).2.2.2)
  have hs := intervalIntegral.integral_add
    (hXi.const_mul (8*((Module.finrank ℝ E:ℝ)+4)*A^2)) (hFi.const_mul (4*A^4))
  rw [hs,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hb
  exact hb

end RicciFlow.VolumeDichotomy

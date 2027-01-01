/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.FisherDeficits
import RicciFlow.Bamler.Score.Fisher
import RicciFlow.Analysis.Heat.Evolving.BochnerComponents
/-!
# Quantitative near Fisher saturation

EntropyRevision cor:fisher-near-saturation. All displayed scalar and weighted
integral conclusions refer to the actual canonical frozen score, with the same
K,hK throughout. No unweighted Hessian control or geometric splitting is claimed.
Kernel existence and pseudolocality remain separate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Metric.Family
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- All quantitative analytic conclusions of near Fisher saturation, with
actual weighted Hessian and metric-defect integrals and their exact constants.
No unweighted bound or geometric splitting is asserted. -/
theorem kernelFisher_near_saturation
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (v : TangentSpace I x) (hv : (g t).inner x v v = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hnear : 1 - ε ≤ kernelFisherForm hK has hst htb x v v) :
    let info := kernelScoreSecondMoment g K s t x v
    let G := kernelFrozenScoreGradient g K s t x v
    let D := kernelScoreReverseDeficit g K s t x v
    let C := kernelScoreCauchyDeficit g K s t x v
    (0 < info ∧ info ≤ 1/(2*(t-s))) ∧
    (g t).inner x (v-(2*(t-s)) • G) (v-(2*(t-s)) • G) ≤ ε ∧
    (0 ≤ D ∧ D ≤ ε*info ∧ ε*info ≤ ε/(2*(t-s))) ∧
    (0 ≤ C ∧ C ≤ ε*info/(2*(t-s))) ∧
    (∫ r in s..t, (r-s)*kernelHeatHessianEnergy g K s t (kernelScore K t s x v) x r) ≤
      ε*info/4 ∧
    (∫ r in s..t, (r-s)*kernelHeatMetricDefect g K s t (kernelScore K t s x v) x r) ≤
      ε*info/2 := by
  dsimp only
  have ht : 0 < 2*(t-s) := by positivity
  have hupper := kernelFisherForm_le_metric hK hg has hst htb hSR x v
  rw [hv,kernelFisherForm_eq_secondMoment] at hupper
  rw [kernelFisherForm_eq_secondMoment] at hnear
  have hIp : 0 < kernelScoreSecondMoment g K s t x v := by
    exact (mul_pos_iff_of_pos_left ht).mp (lt_of_lt_of_le (sub_pos.mpr hε1) hnear)
  have hIu : kernelScoreSecondMoment g K s t x v ≤ 1/(2*(t-s)) := by
    apply (le_div_iff₀ ht).mpr
    nlinarith
  have hd := kernelScoreReverseDeficit_nonneg hK hg has hst htb hSR x v
  have hc := kernelScoreCauchyDeficit_nonneg hK has hst htb x v
  have hs := kernelFisher_deficit_square hK has hst htb x v
  have hcs := kernelFisher_deficit_cauchy hK has hst htb x v
  rw [hv,kernelFisherForm_eq_secondMoment] at hs hcs
  have halign : (g t).inner x (v-(2*(t-s)) • kernelFrozenScoreGradient g K s t x v)
      (v-(2*(t-s)) • kernelFrozenScoreGradient g K s t x v) ≤ ε := by
    nlinarith [mul_nonneg ht.le hd]
  have hprod := mul_le_mul_of_nonneg_left
    (show 1-2*(t-s)*kernelScoreSecondMoment g K s t x v ≤ ε by linarith) hIp.le
  have hdu : kernelScoreReverseDeficit g K s t x v ≤ ε*kernelScoreSecondMoment g K s t x v := by
    nlinarith [mul_nonneg ht.le hc]
  have hcu : kernelScoreCauchyDeficit g K s t x v ≤
      ε*kernelScoreSecondMoment g K s t x v/(2*(t-s)) := by
    apply (le_div_iff₀ ht).mpr
    nlinarith
  have hεI : ε*kernelScoreSecondMoment g K s t x v ≤ ε/(2*(t-s)) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hIu hε0
  have hw : ContinuousOn (fun r : ℝ => r-s) (Icc s t) := by fun_prop
  have hn := kernelHeatBochner_weighted_nonneg hK hg has hst htb
    (kernelScore K t s x v) (kernelScore_contMDiff hK has hst htb x v) x
    (fun r => r-s) hw (fun r hr => (sub_pos.mpr hr.1).le) hSR
  have he := kernelHeatDissipation_weighted_components hK hg has hst htb
    (kernelScore K t s x v) (kernelScore_contMDiff hK has hst htb x v) x (fun r => r-s) hw
  have hD := kernelScoreReverseDeficit_eq_integral hK hg has hst htb x v
  refine ⟨⟨hIp,hIu⟩,halign,⟨hd,hdu,hεI⟩,⟨hc,hcu⟩,?_,?_⟩ <;> nlinarith [hn.1,hn.2]
end RicciFlow.Bamler.Score

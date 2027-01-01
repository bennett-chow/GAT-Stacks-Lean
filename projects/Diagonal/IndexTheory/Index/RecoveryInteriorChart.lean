import IndexTheory.Index.InteriorRetainedChartProducer
import IndexTheory.Index.RetainedRadiusLocalization

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RecoveryInteriorChart
open Set Topology
open scoped ContDiff
open InteriorRetainedChartData MixedRadiusPhaseTransition RetainedRadiusLocalization
variable {A E F K : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace (A × E)]

/-- Actual strict-radius interior points admit charts on the SAME retained
exterior. The local membership premise is proved from that radius inequality;
no second graph, radius or surrogate retained set is introduced. -/
theorem exists_strict_radius_data (f : A × E → F) (ℓ : E →L[ℂ] ℂ)
    (P : (A × E) →L[ℝ] K) (δ r : ℝ) (hf : ContDiff ℝ ∞ f)
    (a : A × E) (hr : r<‖P a‖) (hphase : 0<(ℓ a.2).re)
    (R : (F × ℝ) →L[ℝ] A × E)
    (hR : (fderiv ℝ (interiorEquation f ℓ) a).comp R=ContinuousLinearMap.id ℝ _) :
    ∃ I : Data f ℓ (retainedSet f P δ r) (fderiv ℝ (interiorEquation f ℓ) a),
      a ∈ I.chart.source ∧ I.chart.source ⊆ {x | r<‖P x‖} := by
  apply InteriorRetainedChartProducer.exists_actual_data f ℓ (retainedSet f P δ r)
    {x | r<‖P x‖} (isOpen_lt continuous_const P.continuous.norm) hf.contDiffOn
    (fun x hx => ?_) a hr hphase R hR
  change (f x=0 ∧ ¬(x ∈ Metric.ball 0 δ ∧ ‖P x‖<r)) ↔ f x=0
  exact ⟨And.left,fun h => ⟨h,fun hh => (not_lt_of_ge hx.le) hh.2⟩⟩

end IndexTheory.Index.RecoveryInteriorChart
#lint- only unusedArguments simpNF synTaut

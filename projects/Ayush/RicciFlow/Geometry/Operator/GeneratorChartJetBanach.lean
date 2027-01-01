/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GeneratorChartJet
import RicciFlow.Analysis.Calculus.ContinuousMapJets
import RicciFlow.Geometry.Operator.LaplacianChart
import RicciFlow.Geometry.Operator.ScalarGenerator
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator
import DifferentialGeometry.Analysis.Calculus.TimeJet.ClosedJetEvolution
import DifferentialGeometry.Geometry.Operator.Laplacian.ChartAdjoint
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-!
# The actual canonical chart generator on Banach-valued jets

The canonical Laplacian minus potential is an explicit smooth function of
time, chart position, and the actual scalar spatial two-jet. The coefficients
are the actual inverse Gram matrix and contracted Christoffel symbols.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Geometry.Operator
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The canonical second-order chart expression evaluated on a Banach-valued two-jet. -/
def chartGeneratorJetBanach (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ) (α : M)
    (p : (ℝ × E) × F × (E →L[ℝ] F) × (E →L[ℝ] (E →L[ℝ] F))) : F :=
  (∑ i, ∑ j, chartInvGramOnE (g p.1.1) α i j p.1.2 •
    p.2.2.2 (chartModelBasis E i) (chartModelBasis E j)) -
  (∑ k, (∑ i, ∑ j, chartInvGramOnE (g p.1.1) α i j p.1.2 *
    chartChristoffel (g p.1.1) α i j k p.1.2) • p.2.2.1 (chartModelBasis E k)) -
  Q p.1.1 ((extChartAt I α).symm p.1.2) • p.2.1

omit [T2Space M] in
/-- On an open coefficient slab the actual chart jet map is jointly smooth
in time, position and all Banach-valued jet variables. -/
theorem contDiffOn_chartGeneratorJetBanach (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    (α : M) : ContDiffOn ℝ ∞ (chartGeneratorJetBanach (F := F) g Q α)
      ((J ×ˢ (extChartAt I α).target) ×ˢ univ) := by
  let X := (ℝ × E) × F × (E →L[ℝ] F) × (E →L[ℝ] (E →L[ℝ] F))
  have hA (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartInvGramOnE (g p.1) α i j p.2)
      (J ×ˢ (extChartAt I α).target) := by
    simpa only [(isOpen_extChartAt_target α).interior_eq] using
      chartInvGramOnE_contDiffOn_of_contMDiffOn g hg α i j
  have hΓ (i j k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartChristoffel (g p.1) α i j k p.2)
      (J ×ˢ (extChartAt I α).target) := by
    simpa only [(isOpen_extChartAt_target α).interior_eq] using
      chartChristoffelOnE_contDiffOn_of_contMDiffOn g hg hJ.uniqueDiffOn α i j k
  have hQc : ContDiffOn ℝ ∞ (fun p : ℝ × E => Q p.1 ((extChartAt I α).symm p.2))
      (J ×ˢ (extChartAt I α).target) := scalarOnE_contDiffOn_prod α hQ
  have hEval1 (k : Fin (Module.finrank ℝ E)) :
      ContDiff ℝ ∞ (fun p : X => p.2.2.1 (chartModelBasis E k)) := by fun_prop
  have hEval2 (i j : Fin (Module.finrank ℝ E)) :
      ContDiff ℝ ∞ (fun p : X => p.2.2.2 (chartModelBasis E i) (chartModelBasis E j)) := by
    fun_prop
  have hVal : ContDiff ℝ ∞ (fun p : X => p.2.1) := by fun_prop
  apply ContDiffOn.sub
  · apply ContDiffOn.sub
    · refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
      exact ((hA i j).comp contDiffOn_fst (fun p hp => hp.1)).smul (hEval2 i j).contDiffOn
    · refine ContDiffOn.sum fun k _ => ?_
      apply ContDiffOn.smul
      · refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
        exact (((hA i j).mul (hΓ i j k)).comp contDiffOn_fst (fun p hp => hp.1))
      · exact (hEval1 k).contDiffOn
  · exact (hQc.comp contDiffOn_fst (fun p hp => hp.1)).smul hVal.contDiffOn

omit [T2Space M] [I.Boundaryless] in
/-- On an actual smooth compact family, evaluating the Banach generator
recovers precisely the original scalar chart generator and scalar two-jet. -/
theorem chartGeneratorJetBanach_eval
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ) (α : M)
    {u : E → C(P, ℝ)} {x : E} (hu : ContDiffAt ℝ ∞ u x) (t : ℝ) (p : P) :
    chartGeneratorJetBanach g Q α ((t, x), jet2 u x) p =
      chartGeneratorJet g Q α ((t, x), jet2 (fun y => u y p) x) := by
  change (ContinuousMap.evalCLM ℝ p)
    (chartGeneratorJetBanach g Q α ((t, x), jet2 u x)) = _
  simp only [chartGeneratorJetBanach, chartGeneratorJet, jet2, map_sub, map_sum,
    map_smul, ContinuousMap.evalCLM_apply, smul_eq_mul]
  simp only [ContinuousMap.eval_fderiv hu, ContinuousMap.eval_fderiv_fderiv hu]

end RicciFlow.Geometry.Operator

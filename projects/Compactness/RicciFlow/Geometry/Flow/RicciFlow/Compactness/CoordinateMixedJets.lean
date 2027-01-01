/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.CoordinateConvergence
import RicciFlow.Geometry.Operator.ChartCoefficientConvergence
import RicciFlow.Analysis.Calculus.Compactness.JointMixedJetConvergence
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothnessScalar

/-! # Actual parabolic coordinate coefficient jets for convergent Ricci flows -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Flow.Compactness
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The actual principal, drift and scalar-potential coefficients are jointly
smooth through the endpoints of a closed Ricci flow working window. -/
theorem contDiffOn_chart_coefficients_closed_window
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular) (p : M) :
    (∀ i j, ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartInvGramOnE (S.base.metric z.1) p i j z.2)
      (Icc c b ×ˢ (extChartAt I p).target)) ∧
    (∀ k, ContDiffOn ℝ ∞
      (fun z : ℝ × E => -∑ i, ∑ j, chartInvGramOnE (S.base.metric z.1) p i j z.2 *
        chartChristoffel (S.base.metric z.1) p i j k z.2)
      (Icc c b ×ˢ (extChartAt I p).target)) ∧
    ContDiffOn ℝ ∞
      (fun z : ℝ × E => metricScalarAt (S.base.metric z.1) ((extChartAt I p).symm z.2))
      (Icc c b ×ˢ (extChartAt I p).target) := by
  have hm := solution_metricCLMSection_contMDiffOn_closed
    S hS hac hcb (by rw [hcarrier]) hreg
  have hi (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartInvGramOnE (S.base.metric z.1) p i j z.2)
      (Icc c b ×ˢ (extChartAt I p).target) := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartInvGramOnE_contDiffOn_of_contMDiffOn S.base.metric hm p i j
  have hΓ (i j k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartChristoffel (S.base.metric z.1) p i j k z.2)
      (Icc c b ×ˢ (extChartAt I p).target) := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartChristoffelOnE_contDiffOn_of_contMDiffOn S.base.metric hm (uniqueDiffOn_Icc hcb) p i j k
  refine ⟨hi, fun k => ?_, ?_⟩
  · exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hi i j).mul (hΓ i j k)).neg
  · simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq, scalarOnE] using
      chartScalar_contDiffOn_of_contMDiffOn S.base.metric hm p

/-- The actual contracted Christoffel drift converges smoothly in spacetime
under intrinsic Ricci flow convergence. -/
theorem mapCInfConvergenceOnCompacts_spacetime_chartDrift
    {D : RealTimeInterval} (S : ℕ → SolutionOn (I := I) (M := M) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (S₀ : SolutionOn (I := I) (M := M) D) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r ((S n).base.metric t) (S₀.base.metric t) R < ε)
    (p : M) (k : Fin (Module.finrank ℝ E)) :
    MapCInfConvergenceOnCompacts (Ioo c b ×ˢ (extChartAt I p).target)
      (fun n z => -∑ i, ∑ j, chartInvGramOnE ((S n).base.metric z.1) p i j z.2 *
        chartChristoffel ((S n).base.metric z.1) p i j k z.2)
      (fun z => -∑ i, ∑ j, chartInvGramOnE (S₀.base.metric z.1) p i j z.2 *
        chartChristoffel (S₀.base.metric z.1) p i j k z.2) := by
  have hs (T : SolutionOn (I := I) (M := M) D) (hT : IsSolutionOn T)
      (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartGramOnE (T.base.metric z.1) p i j z.2)
      (Ioo c b ×ˢ (extChartAt I p).target) :=
    (chartGramOnE_joint_contDiffOn T.base.metric (Icc c b)
      (solution_metricCLMSection_contMDiffOn_closed T hT hac hcb (by rw [hcarrier]) hreg)
      p i j).mono (prod_mono_left Ioo_subset_Icc_self)
  exact RicciFlow.Geometry.Operator.mapCInfConvergence_joint_chartDrift
    (fun n => (S n).base.metric) S₀.base.metric p
    (isOpen_Ioo.prod (isOpen_extChartAt_target p)) (fun _ hz => hz.2)
    (fun n => hs (S n) (hS n)) (hs S₀ hS₀)
    (mapCInfConvergenceOnCompacts_spacetime_chartGram
      S hS S₀ hS₀ hac hcb hcarrier hreg R hconv p) k

/-- All actual principal, drift and scalar-potential mixed jets converge uniformly
on a compact working cylinder contained in the original open time window. -/
theorem tendstoUniformlyOn_mixed_chart_coefficient_jets
    {D : RealTimeInterval} (S : ℕ → SolutionOn (I := I) (M := M) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (S₀ : SolutionOn (I := I) (M := M) D) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r ((S n).base.metric t) (S₀.base.metric t) R < ε)
    (p : M)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hJc : IsCompact J) (hJt : J ⊆ Ioo c b)
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) (q r : ℕ) :
    (∀ i j, TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => chartInvGramOnE ((S n).base.metric t) p i j y) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => chartInvGramOnE (S₀.base.metric t) p i j y) J z.1) z.2) atTop (J ×ˢ K)) ∧
    (∀ k, TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => -∑ i, ∑ j, chartInvGramOnE ((S n).base.metric t) p i j y *
          chartChristoffel ((S n).base.metric t) p i j k y) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => -∑ i, ∑ j, chartInvGramOnE (S₀.base.metric t) p i j y *
          chartChristoffel (S₀.base.metric t) p i j k y) J z.1) z.2) atTop (J ×ˢ K)) ∧
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => metricScalarAt ((S n).base.metric t) ((extChartAt I p).symm y)) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => metricScalarAt (S₀.base.metric t) ((extChartAt I p).symm y)) J z.1) z.2)
      atTop (J ×ˢ K) := by
  have hs (T : SolutionOn (I := I) (M := M) D) (hT : IsSolutionOn T) :=
    contDiffOn_chart_coefficients_closed_window T hT hac hcb hcarrier hreg p
  have hsub : Ioo c b ×ˢ (extChartAt I p).target ⊆ Icc c b ×ˢ (extChartAt I p).target :=
    prod_mono_left Ioo_subset_Icc_self
  refine ⟨fun i j => ?_, fun k => ?_, ?_⟩
  · exact RicciFlow.Analysis.Compactness.tendstoUniformlyOn_mixed_within_jets_of_mapCInf
      isOpen_Ioo (isOpen_extChartAt_target p) hJ hJc hJt hK hKt
      (mapCInfConvergenceOnCompacts_spacetime_chartInvGram
        S hS S₀ hS₀ hac hcb hcarrier hreg R hconv p i j)
      (fun n => ((hs (S n) (hS n)).1 i j).mono hsub) (((hs S₀ hS₀).1 i j).mono hsub) q r
  · exact RicciFlow.Analysis.Compactness.tendstoUniformlyOn_mixed_within_jets_of_mapCInf
      isOpen_Ioo (isOpen_extChartAt_target p) hJ hJc hJt hK hKt
      (mapCInfConvergenceOnCompacts_spacetime_chartDrift
        S hS S₀ hS₀ hac hcb hcarrier hreg R hconv p k)
      (fun n => ((hs (S n) (hS n)).2.1 k).mono hsub) (((hs S₀ hS₀).2.1 k).mono hsub) q r
  · exact RicciFlow.Analysis.Compactness.tendstoUniformlyOn_mixed_within_jets_of_mapCInf
      isOpen_Ioo (isOpen_extChartAt_target p) hJ hJc hJt hK hKt
      (mapCInfConvergenceOnCompacts_spacetime_metricScalar
        S hS S₀ hS₀ hac hcb hcarrier hreg R hconv p)
      (fun n => (hs (S n) (hS n)).2.2.mono hsub) ((hs S₀ hS₀).2.2.mono hsub) q r

end RicciFlow.Geometry.Flow.Compactness

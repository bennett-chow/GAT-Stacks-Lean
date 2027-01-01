/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.CoordinateMixedJets
import RicciFlow.Geometry.Flow.RicciFlow.BackwardRegularity
import RicciFlow.Analysis.Calculus.Compactness.FiniteLinearCombination
import DifferentialGeometry.Analysis.Schauder.Parabolic.Chart.Operator

/-! # Actual backward geometry in the unchanged model coordinates -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Flow.Compactness
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
omit [SigmaCompactSpace M] in
/-- Actual inverse metric, Christoffel symbols and scalar curvature are smooth
on a backward-time set whose reflection stays in the original regular interval. -/
theorem contDiffOn_backward_model_geometry {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (B : ℝ) (p : M) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hJreg : ∀ t ∈ J, B - t ∈ D.regular) :
    (∀ i j, ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartInvGramOnE (S.base.metric (B - z.1)) p i j z.2)
      (J ×ˢ (extChartAt I p).target)) ∧
    (∀ i j k, ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartChristoffel (S.base.metric (B - z.1)) p i j k z.2)
      (J ×ˢ (extChartAt I p).target)) ∧
    ContDiffOn ℝ ∞
      (fun z : ℝ × E => metricScalarAt (S.base.metric (B - z.1)) ((extChartAt I p).symm z.2))
      (J ×ˢ (extChartAt I p).target) := by
  have hm := RicciFlow.Geometry.Flow.contMDiffOn_reverse_solution_metric S hS B hJreg
  refine ⟨fun i j => ?_, fun i j k => ?_, ?_⟩
  · simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartInvGramOnE_contDiffOn_of_contMDiffOn (fun t => S.base.metric (B - t)) hm p i j
  · simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartChristoffelOnE_contDiffOn_of_contMDiffOn (fun t => S.base.metric (B - t))
        hm hJ p i j k
  · simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq, scalarOnE] using
      chartScalar_contDiffOn_of_contMDiffOn (fun t => S.base.metric (B - t)) hm p

/-- Intrinsic convergence of the same Ricci flows gives canonical smooth
convergence of actual inverse metric, Christoffel and scalar coordinates after
exact backward-time reflection, with no additional subsequence. -/
theorem mapCInfConvergence_backward_model_geometry
    {D : RealTimeInterval} (S : ℕ → SolutionOn (I := I) (M := M) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (S₀ : SolutionOn (I := I) (M := M) D) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hreg : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ Q : Set M, IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn Q r ((S n).base.metric t) (S₀.base.metric t) R < ε)
    (B : ℝ) (p : M) :
    (∀ i j, MapCInfConvergenceOnCompacts
      (Ioo (B - b) (B - c) ×ˢ (extChartAt I p).target)
      (fun n z => chartInvGramOnE ((S n).base.metric (B - z.1)) p i j z.2)
      (fun z => chartInvGramOnE (S₀.base.metric (B - z.1)) p i j z.2)) ∧
    (∀ i j k, MapCInfConvergenceOnCompacts
      (Ioo (B - b) (B - c) ×ˢ (extChartAt I p).target)
      (fun n z => chartChristoffel ((S n).base.metric (B - z.1)) p i j k z.2)
      (fun z => chartChristoffel (S₀.base.metric (B - z.1)) p i j k z.2)) ∧
    MapCInfConvergenceOnCompacts
      (Ioo (B - b) (B - c) ×ˢ (extChartAt I p).target)
      (fun n z => metricScalarAt ((S n).base.metric (B - z.1)) ((extChartAt I p).symm z.2))
      (fun z => metricScalarAt (S₀.base.metric (B - z.1)) ((extChartAt I p).symm z.2)) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let F : ℝ × E → ℝ × E := fun z => (B - z.1, z.2)
  let U := Ioo (B - b) (B - c) ×ˢ (extChartAt I p).target
  let V := Ioo c b ×ˢ (extChartAt I p).target
  have hU : IsOpen U := isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) p)
  have hV : IsOpen V := isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) p)
  have hF : ContDiffOn ℝ ∞ F U :=
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
  have hmap : MapsTo F U V := by
    intro z hz
    exact ⟨⟨by dsimp [F]; linarith [hz.1.2], by dsimp [F]; linarith [hz.1.1]⟩, hz.2⟩
  have hs (A : SolutionOn (I := I) (M := M) D) (hA : IsSolutionOn A) :
      (∀ i j, ContDiffOn ℝ ∞
        (fun z : ℝ × E => chartInvGramOnE (A.base.metric z.1) p i j z.2) V) ∧
      (∀ i j k, ContDiffOn ℝ ∞
        (fun z : ℝ × E => chartChristoffel (A.base.metric z.1) p i j k z.2) V) ∧
      ContDiffOn ℝ ∞
        (fun z : ℝ × E => metricScalarAt (A.base.metric z.1) ((extChartAt I p).symm z.2)) V := by
    have hm := hA.smoothMetric.metricCLMSection_contMDiffOn
      (J := Ioo c b) (fun t ht => hreg ⟨hac.trans ht.1, ht.2⟩)
    refine ⟨fun i j => ?_, fun i j k => ?_, ?_⟩
    · simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
        chartInvGramOnE_contDiffOn_of_contMDiffOn A.base.metric hm p i j
    · simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
        chartChristoffelOnE_contDiffOn_of_contMDiffOn A.base.metric hm
          isOpen_Ioo.uniqueDiffOn p i j k
    · simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq, scalarOnE] using
        chartScalar_contDiffOn_of_contMDiffOn A.base.metric hm p
  refine ⟨fun i j => ?_, fun i j k => ?_, ?_⟩
  · have hh := mapCInfConvergenceOnCompacts_spacetime_chartInvGram
      S hS S₀ hS₀ hac hcb hcarrier hreg R hconv p i j
    have ht := hh.precomp hU hV hF hmap
      (fun n => (hs (S n) (hS n)).1 i j) ((hs S₀ hS₀).1 i j)
    exact ht
  · have hh := mapCInfConvergenceOnCompacts_spacetime_chartChristoffel
      S hS S₀ hS₀ hac hcb hcarrier hreg R hconv p i j k
    have ht := hh.precomp hU hV hF hmap
      (fun n => (hs (S n) (hS n)).2.1 i j k) ((hs S₀ hS₀).2.1 i j k)
    exact ht
  · have hh := mapCInfConvergenceOnCompacts_spacetime_metricScalar
      S hS S₀ hS₀ hac hcb hcarrier hreg R hconv p
    have ht := hh.precomp hU hV hF hmap
      (fun n => (hs (S n) (hS n)).2.2) (hs S₀ hS₀).2.2
    exact ht

end RicciFlow.Geometry.Flow.Compactness

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.AdjointChartCoefficients
import RicciFlow.Geometry.Metric.ChartFieldContinuity
import RicciFlow.Analysis.Calculus.Compactness.PositiveUniformLimits

/-! # Positive actual density on a reflected compact chart slab -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem continuousOn_chartDensity_closed
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hg : LocallySmoothOn g (Icc a b)) (p : M) :
    ContinuousOn (fun q : ℝ × E => chartDensityOnE (g q.1) p q.2)
      (Icc a b ×ˢ (extChartAt I p).target) :=
  RicciFlow.Geometry.Metric.continuousOn_chartDensity_of_gram
    (fun q : ℝ × E => g q.1) p Prod.snd
    (fun i j => (chartGramOnE_joint_contDiffOn g (Icc a b) hg.contMDiffOn p i j).continuousOn)

/-- The actual reflected coordinate density has one positive lower bound on a
compact true chart slab. Actual local endpoint witnesses suffice. -/
theorem reflected_chartDensity_lower_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b c d : ℝ}
    (hg : LocallySmoothOn g (Icc a b)) (had : a ≤ -d) (hcb : -c ≤ b) (p : M)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKU : K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc c d, ∀ y ∈ K,
      m ≤ chartDensityOnE (g (-t)) p ((toEuclidean (E := E)).symm y) := by
  let Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let F : ℝ × Ec → ℝ × E := fun q => (-q.1, (toEuclidean (E := E)).symm q.2)
  have hF : Continuous F :=
    continuous_fst.neg.prodMk ((toEuclidean (E := E)).symm.continuous.comp continuous_snd)
  have hm : MapsTo F (Icc c d ×ˢ K) (Icc a b ×ˢ (extChartAt I p).target) := by
    intro q hq
    exact ⟨⟨by dsimp [F]; linarith [hq.1.2], by dsimp [F]; linarith [hq.1.1]⟩,
      hKU hq.2⟩
  have hc : ContinuousOn
      (fun q : ℝ × Ec => chartDensityOnE (g (-q.1)) p ((toEuclidean (E := E)).symm q.2))
      (Icc c d ×ˢ K) := by
    simpa only [Function.comp_def, F] using
      (continuousOn_chartDensity_closed g hg p).comp hF.continuousOn hm
  obtain ⟨m, hm, hb⟩ :=
    RicciFlow.Analysis.Calculus.Compactness.exists_positive_lower_bound_on_compact
      (isCompact_Icc.prod hK) hc (fun q hq => chartDensity_pos _ p
        (extChartAt_symm_mem_trivializationAt_baseSet p (hKU hq.2)))
  exact ⟨m, hm, fun t ht y hy => hb (t, y) ⟨ht, hy⟩⟩
end RicciFlow.Geometry.Metric.Family

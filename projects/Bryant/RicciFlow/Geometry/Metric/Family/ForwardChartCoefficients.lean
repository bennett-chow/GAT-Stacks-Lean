/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.VolumeRateChart
import DifferentialGeometry.Analysis.Schauder.Parabolic.Chart.Operator

/-! # Actual forward coefficients on the full original time slab -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual forward principal and drift coefficients are jointly smooth in
the fixed Euclidean chart throughout the original closed slab. -/
theorem forward_chart_coefficients_contDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b)) (p : M) :
    (∀ i j, ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        parabolicChartPrincipalCoefficient g p i j
          (parabolicPoint q.1 q.2))
      (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))) ∧
    ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ∑ i, parabolicChartDriftCoefficient g p i
          (parabolicPoint q.1 q.2) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
      (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) := by
  let Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let F : ℝ × Ec → ℝ × E := fun q => (q.1, (toEuclidean (E := E)).symm q.2)
  have hF : ContDiff ℝ ∞ F :=
    contDiff_fst.prodMk ((toEuclidean (E := E)).symm.contDiff.comp contDiff_snd)
  have hm : MapsTo F
      (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))
      (Icc a b ×ˢ (extChartAt I p).target) := by
    intro q hq
    exact ⟨hq.1, hq.2⟩
  have hi (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun q : ℝ × Ec => parabolicChartPrincipalCoefficient g p i j
        (parabolicPoint q.1 q.2))
      (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) := by
    have h := chartInvGramOnE_contDiffOn_of_contMDiffOn g hg.contMDiffOn p i j
    rw [(isOpen_extChartAt_target p).interior_eq] at h
    simpa only [Function.comp_def, F, parabolicChartPrincipalCoefficient,
      euclideanChartPoint, chartInvGramOnE, parabolicPoint_time, parabolicPoint_space] using
      h.comp hF.contDiffOn hm
  have hΓ (i j k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun q : ℝ × Ec => parabolicChartChristoffelCoefficient g p i j k
        (parabolicPoint q.1 q.2))
      (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) := by
    have h := chartChristoffelOnE_contDiffOn_of_contMDiffOn
      g hg.contMDiffOn (uniqueDiffOn_Icc hab) p i j k
    rw [(isOpen_extChartAt_target p).interior_eq] at h
    simpa only [Function.comp_def, F, parabolicChartChristoffelCoefficient,
      parabolicPoint_time, parabolicPoint_space] using h.comp hF.contDiffOn hm
  refine ⟨hi, ?_⟩
  · exact ContDiffOn.sum fun k _ =>
      ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (hi i j).mul (hΓ i j k)).neg).smul contDiffOn_const
end RicciFlow.Geometry.Metric.Family

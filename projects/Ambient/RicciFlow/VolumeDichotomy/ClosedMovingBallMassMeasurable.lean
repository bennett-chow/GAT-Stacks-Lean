/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallCurvatureTransfer
import RicciFlow.VolumeDichotomy.CompactCurvatureBounds
import RicciFlow.VolumeDichotomy.TangentMovingVolumeContinuity

/-! # Time measurability of the curvature mass of a moving measurable region -/

noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A jointly measurable family of regions has measurable time-slice curvature mass
on a smoothly evolving compact manifold, including the endpoints of the time interval. -/
theorem measurable_comparisonSetCurvatureMass
    (G : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hg : LocallySmoothOn G J)
    (P : ℝ → Set M) (hP : MeasurableSet {z : J × M | z.2 ∈ P z.1})
    (ε : ℝ) (hε : ε ≤ 2) :
    Measurable (fun t : J => comparisonSetCurvatureMass (G t) (P t) ε) := by
  classical
  let σ (z : J × M) : ℝ × M := (z.1, z.2)
  have hσ : Continuous σ := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hσJ (z : J × M) : σ z ∈ J ×ˢ univ := ⟨z.1.2, mem_univ _⟩
  let μ := riemannianVolumeMeasure I M (G 0)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (G 0)
  let D (z : J × M) := ENNReal.ofReal (riemannianVolumeDensity (G 0) (G z.1) z.2)
  let V (z : J × M) := ENNReal.ofReal (riemannNorm (G z.1) z.2 ^ (2 - ε))
  have hρ := riemannianVolumeDensity_family_continuousOn (G 0) G
    (fun x i j => (chartGramMatrix_joint_contMDiffOn G J hg.contMDiffOn x i j).continuousOn)
  have hD : Measurable D :=
    ENNReal.measurable_ofReal.comp ((hρ.comp_continuous hσ hσJ).measurable)
  have hc := (curvDerivNormSq_joint_continuousOn_of_joint_metric G hg.contMDiffOn 0).sqrt
  have he (g : SmoothRiemannianMetric I M) (x : M) :
      Real.sqrt (curvDerivNormSq 0 g x) = riemannNorm g x := by
    rw [curvDerivNormSq, curvCovDeriv_normSq_eq]
    rfl
  simp only [he] at hc
  have hV : Measurable V := ENNReal.measurable_ofReal.comp
    (((Real.continuous_rpow_const (sub_nonneg.mpr hε)).comp
      (hc.comp_continuous hσ hσJ)).measurable)
  let A := {z : J × M | z.2 ∈ P z.1}
  have hF := ((hD.mul hV).indicator hP).lintegral_prod_right' (ν := μ)
  convert hF using 1
  funext t
  have hPt : MeasurableSet (P t) := measurable_prodMk_left hP
  change comparisonSetCurvatureMass (G t) (P t) ε =
    ∫⁻ x, A.indicator (fun z => D z * V z) (t,x) ∂μ
  have hi (x : M) : A.indicator (fun z => D z * V z) (t,x) =
      (P t).indicator (fun x => D (t,x) * V (t,x)) x := by
    by_cases hx : x ∈ P t
    · rw [indicator_of_mem (show (t,x) ∈ A from hx),indicator_of_mem hx]
    · rw [indicator_of_notMem (show (t,x) ∉ A from hx),indicator_of_notMem hx]
  simp_rw [hi]
  rw [lintegral_indicator hPt, comparisonSetCurvatureMass, riemannianVolumeMeasure_eq_withDensity
    (G 0) (G t)]
  exact setLIntegral_withDensity_eq_lintegral_mul₀
    (hD.comp measurable_prodMk_left).aemeasurable (hV.comp measurable_prodMk_left).aemeasurable hPt

end RicciFlow.VolumeDichotomy

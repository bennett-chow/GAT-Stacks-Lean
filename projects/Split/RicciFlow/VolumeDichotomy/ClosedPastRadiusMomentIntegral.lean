/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentMeasure
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentSpacetime
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentRegion
import RicciFlow.Geometry.Flow.RicciFlow.Interval

/-! # The actual past P-star curvature integral from explicit geometric radius tails -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The literal manuscript/Peng comparison integral, not a substituted fixed
measure, satisfies the dimension-four scale bound. The geometric sublevel and
coarse-volume estimates remain the only unproved quantitative inputs. -/
theorem closedPast_parabolic_curvature_integral_of_radius_volume
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S)
    (hD : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    (K : KernelFunction M) (R : ℝ≥0) (hR : 0 < R) (p : M)
    (hK : IsEvolvingHeatKernel S.base.metric (-2*(R:ℝ)^2) 0 K)
    (hflow : IsRicciFlowOn S.base.metric (Icc (-2*(R:ℝ)^2) 0))
    (hwindow : Icc (-2*(R:ℝ)^2) 0 ⊆ D.carrier)
    {ε A B : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcoarse : riemannianSpacetimeMeasure (S.base.metric 0) S.base.metric (-(R:ℝ)^2) 0
      (closedPastKernelMomentRegion R hK p) ≤ ENNReal.ofReal (B*(R:ℝ)^6))
    (htail : ∀ s ∈ Ioc (0 : ℝ) (R:ℝ),
      riemannianSpacetimeMeasure (S.base.metric 0) S.base.metric (-(R:ℝ)^2) 0
        (closedPastKernelMomentRegion R hK p ∩
          {z | curvatureRadius S z.2 z.1 ≤ ENNReal.ofReal s}) ≤
            ENNReal.ofReal (A*(R:ℝ)^(2+ε)*s^(4-ε))) :
    (∫⁻ t in Icc (-(R:ℝ)^2) 0,
      comparisonSetCurvatureMass (S.base.metric t)
        (closedMomentParabolicSlice S.base.metric K R p t) ε) ≤
        ENNReal.ofReal ((B+(4-2*ε)*A/ε)*(R:ℝ)^(2+2*ε)) := by
  let U := closedPastMomentRegion S.base.metric K R p
  have hregion : closedPastKernelMomentRegion R hK p = U :=
    closedPastKernelMomentRegion_eq R hK p
  have hcoarseU := hcoarse
  rw [hregion] at hcoarseU
  have htailU := htail
  simp only [hregion] at htailU
  let w := fun z : ℝ × M => ENNReal.ofReal (riemannNorm (S.base.metric z.1) z.2 ^ (2-ε))
  let F := U.indicator w
  have hU : MeasurableSet U := measurableSet_closedPastMomentRegion S.base.metric K R p
  have hsub : Icc (-(R:ℝ)^2) 0 ⊆ Icc (-2*(R:ℝ)^2) 0 :=
    Icc_subset_Icc (by nlinarith [sq_nonneg (R:ℝ)]) le_rfl
  have hwin := hsub.trans hwindow
  have hUt : U ⊆ Icc (-(R:ℝ)^2) 0 ×ˢ (univ : Set M) :=
    fun z hz => ⟨hz.1,mem_univ _⟩
  have hn : ContinuousOn (fun z : ℝ × M => riemannNorm (S.base.metric z.1) z.2) U :=
    hS.continuousOn_riemannNorm.mono (fun z hz => ⟨hwin hz.1,mem_univ _⟩)
  have hw : ContinuousOn w U := ENNReal.continuous_ofReal.comp_continuousOn
    (hn.rpow_const fun _ _ => Or.inr (by linarith : 0 ≤ 2-ε))
  have hF : Measurable F := hw.measurable_piecewise continuousOn_const hU
  have hab : -(R:ℝ)^2 ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
  have hG := hflow.locallySmooth (-(R:ℝ)^2) (hsub ⟨le_rfl,hab⟩) 0
    ⟨by nlinarith [sq_nonneg (R:ℝ)],le_rfl⟩ hab
  have hton := closedPast_lintegral_spacetime_of_locallySmooth
    (S.base.metric 0) S.base.metric hab hG F hF
  have hinner (t : ℝ) (ht : t ∈ Icc (-(R:ℝ)^2) 0) :
      (∫⁻ x, F (t,x) ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (S.base.metric t)) =
        comparisonSetCurvatureMass (S.base.metric t)
        (closedMomentParabolicSlice S.base.metric K R p t) ε := by
    rw [comparisonSetCurvatureMass,← lintegral_indicator
      (measurableSet_closedMomentParabolicSlice S.base.metric K R p t)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ closedMomentParabolicSlice S.base.metric K R p t
    · simp [F,U,closedPastMomentRegion,ht,hx,w]
    · simp [F,U,closedPastMomentRegion,ht,hx,w]
  have hiter := setLIntegral_congr_fun measurableSet_Icc hinner
  rw [hiter,lintegral_indicator hU] at hton
  rw [← hton]
  exact closedPast_curvature_moment_of_radius_volume S hS hD hreg (S.base.metric 0)
    hR hε hε1 hA hB hwin hU hUt hcoarseU htailU

end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentCoarse

/-! # Geometric coarse spacetime volume with the original two-radius history -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bamler I's proved actual-Ricci slice estimate gives the genuine coarse
P-star spacetime volume. Its coefficient is chosen before every flow, pole
and radius, and it needs no entropy lower bound or enlarged history. -/
theorem closedPast_moment_region_volume_le
    (hdim : Module.finrank ℝ E = 4)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S)
    (K : KernelFunction M) (R : ℝ≥0) (hR : 0 < (R : ℝ)) (p : M)
    (hK : IsEvolvingHeatKernel S.base.metric (-2 * (R : ℝ) ^ 2) 0 K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (-2 * (R : ℝ) ^ 2) 0)
    (hflow : Ioo (-2 * (R : ℝ) ^ 2) 0 ⊆ D.regular)
    (hcarrier : Icc (-2 * (R : ℝ) ^ 2) 0 ⊆ D.carrier) :
    riemannianSpacetimeMeasure (S.base.metric 0) S.base.metric (-(R : ℝ) ^ 2) 0
      (closedPastKernelMomentRegion R hK p) ≤
        ENNReal.ofReal (closedPastCoarseVolumeConstant * (R : ℝ) ^ 6) := by
  rw [closedPastKernelMomentRegion_eq]
  let U := closedPastMomentRegion S.base.metric K R p
  let F := U.indicator (fun _ => (1 : ENNReal))
  have hU : MeasurableSet U := measurableSet_closedPastMomentRegion S.base.metric K R p
  have hF : Measurable F := measurable_const.indicator hU
  have hab : -(R : ℝ) ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
  have hg' : MetricFamilyLocallySmoothOn S.base.metric (-(R : ℝ) ^ 2) 0 :=
    hg.mono (by nlinarith [sq_nonneg (R : ℝ)]) le_rfl
  have hton := closedPast_lintegral_spacetime_of_locallySmooth
    (S.base.metric 0) S.base.metric hab hg' F hF
  have hinner (t : ℝ) (ht : t ∈ Icc (-(R : ℝ) ^ 2) 0) :
      (∫⁻ x, F (t,x) ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (S.base.metric t)) =
        riemannianVolumeMeasure 𝓘(ℝ, E) M (S.base.metric t)
          (closedMomentParabolicSlice S.base.metric K R p t) := by
    rw [← lintegral_indicator_one
      (measurableSet_closedMomentParabolicSlice S.base.metric K R p t)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ closedMomentParabolicSlice S.base.metric K R p t
    · simp [F,U,closedPastMomentRegion,ht.1,ht.2,hx]
    · simp [F,U,closedPastMomentRegion,ht.1,ht.2,hx]
  change (∫⁻ z, U.indicator 1 z ∂riemannianSpacetimeMeasure
    (S.base.metric 0) S.base.metric (-(R : ℝ) ^ 2) 0) = _ at hton
  rw [lintegral_indicator_one hU] at hton
  change (riemannianSpacetimeMeasure (S.base.metric 0) S.base.metric (-(R : ℝ) ^ 2) 0) U ≤ _
  rw [hton]
  calc
    _ ≤ ∫⁻ t in Icc (-(R : ℝ) ^ 2) 0,
        ENNReal.ofReal (closedPastCoarseVolumeConstant * (R : ℝ) ^ 4) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      rw [hinner t ht]
      exact closedPast_slice_volume_le hdim S hS K R hR p hK hg hflow hcarrier ht
    _ = ENNReal.ofReal (closedPastCoarseVolumeConstant * (R : ℝ) ^ 6) := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
      simp only [zero_sub,neg_neg]
      rw [← ENNReal.ofReal_mul
        (mul_nonneg closedPastCoarseVolumeConstant_pos.le (pow_nonneg R.coe_nonneg 4))]
      congr 1
      ring

end RicciFlow.VolumeDichotomy

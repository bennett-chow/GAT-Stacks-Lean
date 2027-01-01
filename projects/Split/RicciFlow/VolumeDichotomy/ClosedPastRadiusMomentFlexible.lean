/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentLayercake
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentRadius
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeIntegral

/-! # Actual changing-volume curvature moments from geometric radius tails

The supplied tail has dimension-four homogeneity: coarse volume B r⁶ and
radius-sublevel volume A r ^ (2 + ε) s ^ (4−ε). The quantitative covering estimate
is an explicit geometric input; no curvature-moment bound is assumed.
Bamler III, arXiv:2009.03243v2, Thm_int_curv_bounds_RF_intro, is attributed
at source lines7453–7454 to quantitative stratification and paper-I Theorem9.8.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual spacetime curvature moment follows from the actual curvature
radius tail, with one explicit flow-independent coefficient. -/
theorem closedPast_curvature_moment_of_flexible_radius_volume
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S)
    (hD : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) {r ε η A B : ℝ}
    (hr : 0 < r) (hε1 : ε < 1) (hηε : η < 2 * ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hwindow : Icc (-(r ^ 2)) 0 ⊆ D.carrier) {U : Set (ℝ × M)}
    (hU : MeasurableSet U) (hUt : U ⊆ Icc (-(r ^ 2)) 0 ×ˢ (univ : Set M))
    (hcoarse : riemannianSpacetimeMeasure q S.base.metric (-(r ^ 2)) 0 U ≤
      ENNReal.ofReal (B * r ^ 6))
    (htail : ∀ s ∈ Ioc (0 : ℝ) r,
      riemannianSpacetimeMeasure q S.base.metric (-(r ^ 2)) 0
        (U ∩ {z | curvatureRadius S z.2 z.1 ≤ ENNReal.ofReal s}) ≤
          ENNReal.ofReal (A * r ^ (2 + η) * s ^ (4 - η))) :
    (∫⁻ z in U, ENNReal.ofReal (riemannNorm (S.base.metric z.1) z.2 ^ (2-ε))
      ∂riemannianSpacetimeMeasure q S.base.metric (-(r ^ 2)) 0) ≤
        ENNReal.ofReal ((B + (4-2 * ε) * A/(2 * ε-η)) * r ^ (2 + 2 * ε)) := by
  classical
  let μ := riemannianSpacetimeMeasure q S.base.metric (-(r ^ 2)) 0
  let R := fun z : ℝ × M => curvatureRadius S z.2 z.1
  have hpos : ∀ z ∈ U, 0 < R z := fun z hz =>
    curvatureRadius_pos S hS (hwindow (hUt hz).1) z.2
  have hUP : U ∩ {z | 0 < R z} = U := inter_eq_left.mpr fun z hz => hpos z hz
  have hRc := continuousOn_curvatureRadius S hS hD hreg
  have hext : Measurable ((D.carrier ×ˢ (univ : Set M)).piecewise R (fun _ => 0)) :=
    hRc.measurable_piecewise continuousOn_const (hD.measurableSet.prod MeasurableSet.univ)
  have hRm : AEMeasurable R (μ.restrict U) :=
    hext.aemeasurable.restrict.congr ((ae_restrict_mem hU).mono fun z hz => by
      exact Set.piecewise_eq_of_mem _ _ _ ⟨hwindow (hUt hz).1, mem_univ _⟩)
  have hmass : μ (U ∩ {z | 0 < R z}) ≤ ENNReal.ofReal (B * r ^ 6) := by
    rw [hUP]
    exact hcoarse
  have hsub : ∀ s ∈ Ioc (0 : ℝ) r,
      μ (U ∩ {z | 0 < R z ∧ R z ≤ ENNReal.ofReal s}) ≤
        ENNReal.ofReal ((A * r ^ (2 + η)) * s ^ (4 - η)) := by
    intro s hs
    apply (measure_mono ?_).trans (htail s hs)
    exact fun z hz => ⟨hz.1,hz.2.2⟩
  have hb := MeasureTheory.closedPast_lintegral_capped_inverse_rpow_le_of_sublevel_bound
    μ U R hr (by linarith : 0 < 4-2 * ε) (by linarith : 4-2 * ε < 4-η)
    (mul_nonneg hA (Real.rpow_nonneg hr.le _))
    (mul_nonneg hB (pow_nonneg hr.le _)) hU hRm hmass hsub
  rw [hUP] at hb
  have halgebra : B * r ^ 6 * r ^ (-(4-2 * ε)) +
      ((4-2 * ε) * (A * r ^ (2 + η))/((4 - η)-(4-2 * ε))) *
        r ^ ((4 - η)-(4-2 * ε)) =
        (B + (4-2 * ε) * A/(2 * ε-η)) * r ^ (2 + 2 * ε) := by
    have hd : (4 - η)-(4-2 * ε) = 2 * ε-η := by ring
    rw [hd]
    have h1 : r ^ 6 * r ^ (-(4-2 * ε)) = r ^ (2 + 2 * ε) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hr]
      congr 1
      ring
    have h2 : r ^ (2 + η) * r ^ (2 * ε-η) = r ^ (2 + 2 * ε) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    calc
      _ = B * (r ^ 6 * r ^ (-(4-2 * ε))) +
          ((4-2 * ε) * A/(2 * ε-η)) * (r ^ (2 + η) * r ^ (2 * ε-η)) := by ring
      _ = _ := by rw [h1,h2]; ring
  rw [halgebra] at hb
  apply le_trans ?_ hb
  apply setLIntegral_mono' hU
  intro z hz
  exact closedPast_curvature_weight_le_capped_radius S hS hD
    (hwindow (hUt hz).1) hr hε1 z.2

end RicciFlow.VolumeDichotomy

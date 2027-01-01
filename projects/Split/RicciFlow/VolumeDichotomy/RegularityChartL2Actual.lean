/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityChartBuffer
import RicciFlow.VolumeDichotomy.RegularityChartL2
import RicciFlow.VolumeDichotomy.RegularityChartEnergyActual

/-! # Local spacetime L2 for the arbitrary original heat coordinate -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Metric DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [NeZero (Module.finrank ℝ E)]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ E)) → ℝ)

/-- Every original literal heat coordinate is locally square integrable in
spacetime. The sole buffer is a doubled closed spatial ball inside its actual
chart. Gradient energy, anchoring and the coordinate moment are all derived. -/
theorem SingleHeatCoordinateTest.chart_squared_integral_lt_top
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) (p : M)
    {ε r a b : ℝ} {Y : ℝ → M → ℝ}
    (hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y)
    (hab : a < b) (hband : Icc a b ⊆ Icc (-ε⁻¹) (-ε))
    (α : M) (c : EuStd) {R : ℝ} (hR : 0 < R)
    (houter : ∀ z ∈ closedBall c (2 * R),
      (toEuclidean (E := E)).symm z ∈ (extChartAt 𝓘(ℝ, E) α).target) :
    let q := (r^2)⁻¹
    let v := fun t x => r⁻¹*Y (t/q) x
    (∫⁻ t : Icc a b, ∫⁻ z in ball c R, ENNReal.ofReal
      ((v t.val ((extChartAt 𝓘(ℝ, E) α).symm ((toEuclidean (E := E)).symm z))) ^ 2)) < ⊤ := by
  intro q v
  let : IsFiniteMeasure (volume : Measure (Icc a b)) := ⟨by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  have htime (t : ℝ) (ht : t ∈ Icc a b) : t/q ∈ Icc (-ε⁻¹*r^2) (-ε*r^2) := by
    rw [show t/q = t*r^2 by dsimp only [q]; rw [div_inv_eq_mul]]
    exact ⟨mul_le_mul_of_nonneg_right (hband ht).1 (sq_nonneg r),
      mul_le_mul_of_nonneg_right (hband ht).2 (sq_nonneg r)⟩
  have hs (t : Icc a b) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t.val) :=
    contMDiff_const.mul (hY.spatial_smooth _ (htime t.val t.property))
  have ht (y : M) : Continuous (fun t : Icc a b => v t.val y) := by
    have hc : ContinuousOn (fun s => Y s y) (Icc (-ε⁻¹*r^2) (-ε*r^2)) :=
      fun s hs => (hY.heat s hs y).continuousAt.continuousWithinAt
    exact continuous_const.mul (hc.comp_continuous
      (continuous_subtype_val.div_const q) (fun t => htime t.val t.property))
  have hsmall : closure (ball c R) ⊆ toEuclidean (E := E) ''
      (extChartAt 𝓘(ℝ, E) α).target := by
    intro z hz
    rw [closure_ball c hR.ne'] at hz
    refine ⟨(toEuclidean (E := E)).symm z,
      houter z (closedBall_subset_closedBall (by linarith) hz),
      (toEuclidean (E := E)).apply_symm_apply z⟩
  have he := SingleHeatCoordinateTest.chart_gradient_energy_lt_top (Ω := ball c R)
    κ hmin p hY hab hband α
    measurableSet_ball (by rw [closure_ball c hR.ne']; exact isCompact_closedBall c R) hsmall
  exact chart_squared_integral_lt_top_of_gradient_energy volume α c hR houter
    (fun t : Icc a b => v t.val) hs ht he

/-- Every actual chart center has a positive radius with finite ordinary
spacetime squared coordinate integral. The chart buffer is derived from
openness and is not an additional analytic assumption. -/
theorem SingleHeatCoordinateTest.exists_chart_squared_integral_lt_top
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) (p : M)
    {ε r a b : ℝ} {Y : ℝ → M → ℝ}
    (hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y)
    (hab : a < b) (hband : Icc a b ⊆ Icc (-ε⁻¹) (-ε)) (α : M) :
    let q := (r^2)⁻¹
    let v := fun t x => r⁻¹*Y (t/q) x
    ∃ R : ℝ, 0 < R ∧
      (∫⁻ t : Icc a b, ∫⁻ z in ball
        (toEuclidean (E := E) (extChartAt 𝓘(ℝ, E) α α)) R, ENNReal.ofReal
        ((v t.val ((extChartAt 𝓘(ℝ, E) α).symm ((toEuclidean (E := E)).symm z))) ^ 2)) < ⊤ := by
  intro q v
  obtain ⟨R, hR, hbuffer⟩ := exists_regularity_chart_buffer (E := E) α
  exact ⟨R, hR, SingleHeatCoordinateTest.chart_squared_integral_lt_top κ hmin p hY hab hband
    α (toEuclidean (E := E) (extChartAt 𝓘(ℝ, E) α α)) hR hbuffer⟩

end RicciFlow.VolumeDichotomy

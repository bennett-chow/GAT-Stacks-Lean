/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityChartEnergyIntegral
import RicciFlow.VolumeDichotomy.RegularityLocalEnergyActual

/-! # Ordinary Euclidean chart energy of the arbitrary literal heat test -/
noncomputable section
open Set MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Soliton RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ E)) → ℝ)

/-- The original arbitrary heat coordinate has finite ordinary Euclidean
spacetime gradient energy on every relatively compact chart and strict-past
inner band. Every metric, kernel and energy input is derived from the test. -/
theorem SingleHeatCoordinateTest.chart_gradient_energy_lt_top
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) (p : M)
    {ε r a b : ℝ} {Y : ℝ → M → ℝ}
    (hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y)
    (hab : a < b) (hband : Icc a b ⊆ Icc (-ε⁻¹) (-ε)) (α : M) {Ω : Set EuStd}
    (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := E) '' (extChartAt 𝓘(ℝ, E) α).target) :
    let q := (r^2)⁻¹
    let v := fun t x => r⁻¹*Y (t/q) x
    (∫⁻ t : Icc a b, ∫⁻ z in Ω, ENNReal.ofReal
      (‖fderiv ℝ (fun y : EuStd => scalarOnE (I := 𝓘(ℝ, E)) α (v t.val)
        ((toEuclidean (E := E)).symm y)) z‖^2)) < ⊤ := by
  intro q v
  have hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hY.radius_pos)
  let G := localSignScaledMetric hn q hq
  have hb : b < q := (hband ⟨hab.le, le_rfl⟩).2.trans_lt
    ((neg_neg_of_pos hY.epsilon_pos).trans hq)
  have hmetric : MetricFamilyLocallySmoothOn G a b :=
    localSignScaledMetric_locallySmoothOn (a := a) hn hq hb
  obtain ⟨C, hC, A, hA, hbound⟩ :=
    exists_compact_chart_derivative_integral_bound hmetric (G 0) α hΩ hΩc hΩs
  have htime (t : ℝ) (ht : t ∈ Icc a b) : t/q ∈ Icc (-ε⁻¹*r^2) (-ε*r^2) := by
    rw [show t/q = t*r^2 by dsimp only [q]; rw [div_inv_eq_mul]]
    exact ⟨mul_le_mul_of_nonneg_right (hband ht).1 (sq_nonneg r),
      mul_le_mul_of_nonneg_right (hband ht).2 (sq_nonneg r)⟩
  have hs (t : ℝ) (ht : t ∈ Icc a b) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t) :=
    contMDiff_const.mul (hY.spatial_smooth _ (htime t ht))
  have hphys := SingleHeatCoordinateTest.compact_gradient_energy_lt_top κ hmin p hY hab hband hC
  have hmajor := lintegral_mono (μ := (volume : Measure (Icc a b)))
    (fun t : Icc a b => hbound t.val t.property (v t.val) (hs t.val t.property))
  apply lt_of_le_of_lt hmajor
  rw [lintegral_const_mul' A _ hA]
  exact ENNReal.mul_lt_top hA.lt_top hphys

end RicciFlow.VolumeDichotomy

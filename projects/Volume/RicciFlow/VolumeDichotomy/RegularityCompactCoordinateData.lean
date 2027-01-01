/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoffSaturation
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoffIntegrability
import RicciFlow.VolumeDichotomy.RegularityCoordinateTruncationUnit
import RicciFlow.VolumeDichotomy.ClosedRegularityReduction

/-! # Native finite-measure data for compact approximation of a heat coordinate

The error here is exactly `unitCoordinateError` from
`ClosedRegularityWeakSplitting`, as required by
`HasCompactHeatCoordinateApproximation` in `ClosedRegularityReduction`.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- Any fixed positive value saturation has the genuine spacetime data needed
for the later spatial cutoff. Only the original first energy is integrated. -/
theorem regularityCompactCoordinate_saturation_data
    (hn : normalizedGradientRicciSoliton g f) {Q a b m : ℝ}
    (hQ : 0 < Q) (hab : a < b) (hb : b < Q) (hm : 0 < m)
    (u : ℝ → M → ℝ)
    (hspace : ∀ t ∈ Icc a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u t))
    (hheat : ∀ t ∈ Icc a b, ∀ y, HasDerivAt (fun s => u s y)
      (laplacian (LeviCivita (localSignScaledMetric hn Q hQ t))
        (localSignScaledMetric hn Q hQ t) (u t) y) t)
    (μ : Measure (Icc a b × M)) [IsFiniteMeasure μ]
    (henergy : Integrable (fun z : Icc a b × M =>
      normGradSqFun (localSignScaledMetric hn Q hQ z.1.val) (u z.1.val) z.2) μ) :
    let Y := fun t y => regularityValueTruncation m (u t y)
    let G := localSignScaledMetric hn Q hQ
    Measurable (fun z : Icc a b × M => derivWithin (fun t => Y t z.2) (Icc a b) z.1.val-
      laplacian (LeviCivita (G z.1.val)) (G z.1.val) (Y z.1.val) z.2) ∧
    Integrable (fun z : Icc a b × M => normGradSqFun (G z.1.val) (Y z.1.val) z.2) μ ∧
    Integrable (fun z : Icc a b × M => unitCoordinateError G (Icc a b) Y z.1.val z.2) μ := by
  intro Y G
  let energy := fun z : Icc a b × M => normGradSqFun (G z.1.val) (u z.1.val) z.2
  have hJ := uniqueDiffOn_Icc hab
  have hmetric := localSignScaledMetric_locallySmoothOn (a := a) hn hQ hb
  have hum := measurable_heat_coordinate_on_band G (Icc a b) u hspace hheat
  have hem := measurable_heat_gradient_energy_on_closed_band hmetric u hspace hheat
  have hYs : ∀ t ∈ Icc a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Y t) :=
    fun t ht => (regularityValueTruncation_spatial (hspace t ht) hm).1
  have hYt : ∀ t ∈ Icc a b, ∀ y, DifferentiableAt ℝ (fun s => Y s y) t :=
    fun t ht y => by
      have hd := (regularityValueTruncation_hasDerivAt hm (u t y)).comp t (hheat t ht y)
      change HasDerivAt (fun s => Y s y) _ t at hd
      exact hd.differentiableAt
  have hres : Measurable (fun z : Icc a b × M =>
      derivWithin (fun t => Y t z.2) (Icc a b) z.1.val-
        laplacian (LeviCivita (G z.1.val)) (G z.1.val) (Y z.1.val) z.2) := by
    convert (((regularityValueTruncationSecond_continuous m).measurable.comp hum).neg.mul
      hem) using 1
    ext z
    exact (regularityValueTruncation_heat_residual (G z.1.val)
      (hspace _ z.1.property) (hheat _ z.1.property) (hJ _ z.1.property) hm z.2)
  have hYe := measurable_gradient_energy_on_closed_band hmetric Y
    (fun y t ht => (hYt t ht y).continuousAt.continuousWithinAt) hYs
  have hYeBound : ∀ z : Icc a b × M,
      normGradSqFun (G z.1.val) (Y z.1.val) z.2 ≤ energy z := by
    intro z
    rw [regularityValueTruncation_gradient (G z.1.val)
      ((hspace _ z.1.property).mdifferentiable (by simp) z.2) hm]
    have hh := regularityValueTruncationSlope_mem_Icc m (u z.1.val z.2)
    have he := normGradSqFun_nonneg (G z.1.val) (u z.1.val) z.2
    change _ ≤ normGradSqFun (G z.1.val) (u z.1.val) z.2
    exact mul_le_of_le_one_left he (by nlinarith only [hh.1,hh.2])
  have hYeInt : Integrable (fun z : Icc a b × M =>
      normGradSqFun (G z.1.val) (Y z.1.val) z.2) μ :=
    henergy.mono' hYe.aestronglyMeasurable (ae_of_all μ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (normGradSqFun_nonneg _ _ _)]
      exact hYeBound z)
  have herr : Integrable (fun z : Icc a b × M => regularityNativeCutoffError G
      (Icc a b) Y z.1.val z.2) μ := by
    apply ((henergy.const_mul (2/m)).add ((hYeInt.sub (integrable_const (1 : ℝ))).abs)).mono'
      ((hres.abs).add ((hYe.sub measurable_const).abs)).aestronglyMeasurable
    exact ae_of_all μ fun z => by
      have he := normGradSqFun_nonneg (G z.1.val) (u z.1.val) z.2
      change ‖regularityNativeCutoffError G (Icc a b) Y z.1.val z.2‖ ≤
        (2/m)*normGradSqFun (G z.1.val) (u z.1.val) z.2+
          |normGradSqFun (G z.1.val) (Y z.1.val) z.2-1|
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ regularityNativeCutoffError G
        (Icc a b) Y z.1.val z.2 by dsimp [regularityNativeCutoffError]; positivity)]
      dsimp only [regularityNativeCutoffError]
      rw [regularityValueTruncation_heat_residual (G z.1.val) (hspace _ z.1.property)
        (hheat _ z.1.property) (hJ _ z.1.property) hm z.2,
        abs_mul,abs_neg,abs_of_nonneg he]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (regularityValueTruncationSecond_abs_le hm (u z.1.val z.2)) he) le_rfl
  exact ⟨hres,hYeInt,herr⟩

end RicciFlow.VolumeDichotomy

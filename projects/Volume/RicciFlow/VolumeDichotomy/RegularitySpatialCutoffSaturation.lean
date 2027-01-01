/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoffMeasurable
import RicciFlow.VolumeDichotomy.RegularityCoordinateTruncationSpacetime

/-! # Actual bounded heat coordinates admit native spatial cutoff convergence -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- For a literal bounded saturation of a heat coordinate, every measurability
and integrability input of spatial cutoff convergence follows from the original
first gradient energy. No joint coordinate regularity or second moment occurs. -/
theorem integral_regularitySpatialCutoff_saturated_error_tendsto
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q a b C m : ℝ} (hQ : 0 < Q) (hab : a < b) (hb : b < Q) (hm : 0 < m)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hC : 0 ≤ C)
    (hunit : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hone : ∀ z ≤ (1 : ℝ), χ z = 1)
    (hzero : ∀ z ≥ (2 : ℝ), χ z = 0)
    (hd : ∀ z, |deriv χ z| ≤ C ∧ |deriv (deriv χ) z| ≤ C)
    (u : ℝ → M → ℝ)
    (hspace : ∀ t ∈ Icc a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u t))
    (hheat : ∀ t ∈ Icc a b, ∀ y, HasDerivAt (fun s => u s y)
      (laplacian (LeviCivita (localSignScaledMetric hn Q hQ t))
        (localSignScaledMetric hn Q hQ t) (u t) y) t)
    (μ : Measure (Icc a b × M)) [IsFiniteMeasure μ]
    (henergy : Integrable (fun z : Icc a b × M =>
      normGradSqFun (localSignScaledMetric hn Q hQ z.1.val) (u z.1.val) z.2) μ) :
    let Y := fun t y => regularityValueTruncation m (u t y)
    Tendsto (fun n : ℕ => ∫ z : Icc a b × M,
      regularityNativeCutoffError (localSignScaledMetric hn Q hQ) (Icc a b)
        (fun t y => Y t y*regularitySpatialCutoff hn Q χ ((n : ℝ)+1) t y) z.1.val z.2 ∂μ)
      atTop (𝓝 (∫ z : Icc a b × M, regularityNativeCutoffError
        (localSignScaledMetric hn Q hQ) (Icc a b) Y z.1.val z.2 ∂μ)) := by
  intro Y
  let G := localSignScaledMetric hn Q hQ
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
  exact integral_regularitySpatialCutoff_error_tendsto hn hdim hQ hb hC hχ hunit hone hzero hd
    Y hYs hYt (fun t ht y => regularityValueTruncation_abs_le hm (u t y)) hJ μ hYeInt herr
    (fun n => (measurable_regularitySpatialCutoff_error hn hdim hQ hab hb hχ _
      Y hYs hYt hres).aestronglyMeasurable)

end RicciFlow.VolumeDichotomy

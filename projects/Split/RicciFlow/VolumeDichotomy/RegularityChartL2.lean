/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityChartExtension
import RicciFlow.VolumeDichotomy.RegularityAffineGradientEnergy
import RicciFlow.VolumeDichotomy.RegularityAnchoredAutomatic
import RicciFlow.VolumeDichotomy.RegularitySpacetimeL2Integral

/-! # Local chart L2 from separate continuity and ordinary gradient energy -/
noncomputable section
open Set Filter MeasureTheory Metric DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [NeZero (Module.finrank ℝ E)]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ E)) → ℝ)

/-- The fixed chart extension and Baire anchor turn local gradient energy into
the ordinary local squared moment. No joint smoothness or coordinate moment
is an input. The doubled closed ball is only the spatial chart buffer. -/
theorem chart_squared_integral_lt_top_of_gradient_energy
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T] (τ : Measure T) [IsFiniteMeasure τ]
    (α : M) (c : EuStd) {R : ℝ} (hR : 0 < R)
    (houter : ∀ z ∈ closedBall c (2 * R),
      (toEuclidean (E := E)).symm z ∈ (extChartAt 𝓘(ℝ, E) α).target)
    (v : T → M → ℝ) (hs : ∀ t, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t))
    (ht : ∀ y, Continuous (fun t => v t y))
    (henergy : (∫⁻ t, ∫⁻ z in ball c R, ENNReal.ofReal
      (‖fderiv ℝ (fun y : EuStd => scalarOnE (I := 𝓘(ℝ, E)) α (v t)
        ((toEuclidean (E := E)).symm y)) z‖ ^ 2) ∂volume ∂τ) < ⊤) :
    (∫⁻ t, ∫⁻ z in ball c R, ENNReal.ofReal
      ((v t ((extChartAt 𝓘(ℝ, E) α).symm ((toEuclidean (E := E)).symm z))) ^ 2)
      ∂volume ∂τ) < ⊤ := by
  let χ : ContDiffBump c := ⟨R, 2 * R, hR, by linarith⟩
  let F := fun t => regularityChartExtension α χ (v t)
  have hF (t : T) : ContDiff ℝ (⊤ : ℕ∞) (F t) :=
    regularityChartExtension_contDiff α χ houter (hs t)
  have hFg (t : T) (z : EuStd) (hz : z ∈ ball c R) :
      fderiv ℝ (F t) z = fderiv ℝ
        (fun y : EuStd => scalarOnE (I := 𝓘(ℝ, E)) α (v t)
          ((toEuclidean (E := E)).symm y)) z :=
    (regularityChartExtension_eventuallyEq α χ hz (v t)).fderiv_eq
  have hFE : (∫⁻ t, ∫⁻ z in ball c R, ENNReal.ofReal
      (‖fderiv ℝ (F t) z‖ ^ 2) ∂volume ∂τ) < ⊤ := by
    apply lt_of_eq_of_lt _ henergy
    apply lintegral_congr
    intro t
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [hFg t z hz]
  let U := fun t z => F t (c+R • z)
  have hUs (t : T) : ContDiff ℝ (⊤ : ℕ∞) (U t) :=
    (hF t).comp (contDiff_const.add (ContDiff.const_smul R contDiff_id))
  have hUt (z : EuStd) : Continuous (fun t => U t z) := by
    change Continuous (fun t => χ (c+R • z) *
      v t ((extChartAt 𝓘(ℝ, E) α).symm ((toEuclidean (E := E)).symm (c+R • z))))
    exact continuous_const.mul (ht _)
  have hUE := affine_spacetime_gradient_energy_lt_top τ c hR F hF hFE
  have hUL := spacetime_memLp_of_separate_continuity_gradient_energy τ U hUt hUs hUE
  have hUI := memLp_two_iterated_lintegral_lt_top τ
    (volume.restrict (ball (0 : EuStd) 1)) (Function.uncurry U) hUL
  let J := ENNReal.ofReal |(R^(Module.finrank ℝ EuStd))⁻¹|
  have hJ : J ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr
    (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hR.ne'))))
  have heach (t : T) :
      (∫⁻ z in ball (0 : EuStd) 1, ENNReal.ofReal ((U t z) ^ 2)) =
      J * ∫⁻ z in ball c R, ENNReal.ofReal ((F t z)^2) :=
    lintegral_affine_unitBall c hR _
      (ENNReal.measurable_ofReal.comp ((hF t).continuous.pow 2).measurable)
  have hFI : (∫⁻ t, ∫⁻ z in ball c R, ENNReal.ofReal ((F t z)^2) ∂volume ∂τ) < ⊤ := by
    have hj : J * (∫⁻ t, ∫⁻ z in ball c R, ENNReal.ofReal ((F t z)^2) ∂volume ∂τ) < ⊤ := by
      rw [← lintegral_const_mul' J _ ENNReal.ofReal_ne_top]
      simpa only [← heach, Function.uncurry] using hUI
    by_contra hh
    have htop : (∫⁻ t, ∫⁻ z in ball c R, ENNReal.ofReal ((F t z)^2) ∂volume ∂τ) = ⊤ :=
      top_unique (not_lt.mp hh)
    rw [htop, ENNReal.mul_top hJ] at hj
    exact hj.false
  apply lt_of_eq_of_lt _ hFI
  apply lintegral_congr
  intro t
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  have hχ : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
  simp only [F, regularityChartExtension, hχ, one_mul, scalarOnE_def]

end RicciFlow.VolumeDichotomy

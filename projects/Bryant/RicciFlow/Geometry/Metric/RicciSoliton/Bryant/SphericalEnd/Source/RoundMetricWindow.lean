/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeClassifiedSlab

/-! # Two three-point tests for a metric round slice with arbitrary heat law

Only full support of the sampled probability is used. The angular equilateral
triangle detects the small window, while no three points of the normalized
cylinder can meet the large window.
-/
noncomputable section
open Set Real MeasureTheory Bamler Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped NNReal ENNReal Topology RealInnerProductSpace Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
universe u
private abbrev τ₁ : Iio (0 : ℝ) := ⟨-1, by norm_num⟩
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩

/-- The numerical windows at radius two are intrinsic to the metric and
the support of the measure. -/
theorem round_metric_window_values {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : ProbabilityMeasure X)
    (hs : (μ : Measure X).support = univ) (c : ℝ) (e : X ≃ RoundCylinder)
    (he : ∀ x y, c * dist x y = (cylinderSliceEDist τ₁ (e x) (e y)).toReal) :
    0 < tripleDistanceProbe (triangleWindowTest smallTriangleWidth) c μ ∧
      tripleDistanceProbe (triangleWindowTest largeTriangleWidth) c μ = 0 := by
  let : ConnectedSpace RoundLink := Subtype.connectedSpace
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp : 1 < Module.finrank ℝ (Euc 4))) 0 (by norm_num : 0 ≤ (1 : ℝ)))
  constructor
  · obtain ⟨p, q, r, hpq, hqr, hpr⟩ := roundLink_exists_equilateral
    let P := fun x : RoundLink => e.symm (x, 0)
    have hcos : arccos (-(1 / 2 : ℝ)) = 2 * π / 3 := by
      have hθ : cos (2 * (π / 3)) = -(1 / 2 : ℝ) := by
        rw [cos_two_mul, cos_pi_div_three]
        norm_num
      rw [← hθ, arccos_cos (by positivity) (by linarith [pi_pos])]
      ring
    have hed (x y : RoundLink) (h : ⟪(x : Euc 4), (y : Euc 4)⟫ = -(1 / 2 : ℝ)) :
        c * dist (P x) (P y) = 4 * π / 3 := by
      rw [he]
      simp only [P, Equiv.apply_symm_apply, cylinder_time_one_horizontal_distance, h, hcos]
      ring
    apply tripleDistanceProbe_pos_of_pattern _ _ _ hs (P p, P q, P r)
    apply (triangleWindowTest_pos_iff _ _).2
    simp only [tripleDistances, hed p q hpq, hed q r hqr, hed p r hpr, and_self, mem_Ioo]
    change 5 * π / 4 < 4 * π / 3 ∧ 4 * π / 3 < 3 * π / 2
    constructor <;> linarith [pi_pos]
  · let G := scaleMetric (-4 * (τ₁ : ℝ)) (by norm_num [τ₁]) (roundMetric (E := Euc 4) (n := 3))
    apply measured_scaled_cylinder_triangleWindow_zero G _ _ _ e he
    intro x y
    dsimp [G, τ₁]
    rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sqrt_nonneg _),
      round_length_distance_eq_arccos]
    change _ ≤ 2 * π
    norm_num
    exact arccos_le_pi _

/-- A metric isometry at the actual slab time, composed with inverse
axial dilation, produces the normalized radius-two distance identity. -/
theorem normalized_round_slice_of_length_isometry
    {X : Type*} [MetricSpace X] {t : ℝ} (ht : t ∈ triangleSlab)
    (e : X ≃ RoundCylinder) (he : ∀ x y, edist x y =
      cylinderSliceEDist ⟨t, ht.2.trans_lt (by norm_num)⟩ (e x) (e y)) :
    ∃ j : X ≃ RoundCylinder, ∀ x y, roundSlabMultiplier (-1) t * dist x y =
      (cylinderSliceEDist τ₁ (j x) (j y)).toReal := by
  let s : Iio (0 : ℝ) := ⟨t, ht.2.trans_lt (by norm_num)⟩
  let D := roundTimeDilation s
  let j := e.trans D.symm.toEquiv
  refine ⟨j, fun x y => ?_⟩
  have h := congrArg ENNReal.toReal (roundTimeDilation_edist s (j x) (j y))
  have hDx (z : X) : D (j z) = e z := D.apply_symm_apply _
  change (cylinderSliceEDist s (D (j x)) (D (j y))).toReal = _ at h
  rw [hDx, hDx, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sqrt_nonneg _)] at h
  rw [dist_edist, he, h]
  change (√(-min t (-1)))⁻¹ * (√(-t) * _) = _
  rw [min_eq_left ht.2, inv_mul_cancel_left₀ (sqrt_pos.mpr (neg_pos.mpr s.2)).ne']

end BryantBlueprint.SphericalEnd

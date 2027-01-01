/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldGenerator
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldTestEvolution

/-! # The first-order heat moment at every pole of the steady orbifold -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open BryantBlueprint BryantBlueprint.SphericalEnd
open scoped NNReal ENNReal Topology Manifold ContDiff
universe u v
namespace BryantOrbifold
variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A} {G : MetricFlow.{v} (Iio (0 : ℝ))}
  {e : SliceCoordinates X G} {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}

/-- Every compactly supported nonnegative smooth orbifold test has a uniform quadratic
upper Taylor remainder under the true stationary transition law. The test may meet an
orbifold point, including the pole. -/
theorem CylindricalModel.integral_test_le_generator_taylor (H : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    (φ : SmoothFunction A) (hK : HasCompactSupport (φ : X → ℝ)) (hφ : ∀ y, 0 ≤ φ y) :
    ∃ C : ℝ≥0, ∀ (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : X),
      let τ := (t : ℝ) - s
      (∫ y, φ y ∂(backwardProbabilityIn e t q s : Measure X)) ≤
        φ q + τ * driftedHeatOperator g f φ q + C * τ^2 / 2 := by
  let ψ : SmoothFunction A := ⟨_, smooth_driftedHeatOperator g f φ⟩
  obtain ⟨B,hB⟩ := exists_abs_driftedHeatOperator_le g f φ hK
  have hψK : HasCompactSupport (ψ : X → ℝ) := hasCompactSupport_driftedHeatOperator g f φ hK
  obtain ⟨C,hC⟩ := exists_abs_driftedHeatOperator_le g f ψ hψK
  refine ⟨C, ?_⟩
  intro t s q
  let a : Iio (0 : ℝ) := ⟨s, (mem_Iio.mp s.2).trans (mem_Iio.mp t.2)⟩
  let h (r : ℝ) := r - (a : ℝ)
  let V (r : ℝ) : SmoothFunction A :=
    ⟨fun y => φ y + h r * ψ y + C * (h r)^2 / 2,
      fun p => by
        change ContMDiff model 𝓘(ℝ) ∞ (fun z => φ.lift p z + h r * ψ.lift p z + _)
        exact (((φ.lift p).contMDiff.add ((contMDiff_const (c := h r)).mul
          (ψ.lift p).contMDiff))).add (contMDiff_const (c := (C : ℝ) * (h r)^2 / 2))⟩
  let δ (r : ℝ) y := ψ y + C * h r
  rw [integral_backwardProbabilityIn e t q s φ.continuous]
  apply H.kernelEvolution_le_supersolution he a t s.2 (fun _ h => h.2.trans_lt t.2)
    V δ _ _ _ _ φ hK hφ _ t ⟨s.2.le, le_rfl⟩ q
  · change ContinuousOn (fun z : ℝ × X => φ z.2 + h z.1 * ψ z.2 + C * (h z.1)^2 / 2) _
    exact (((φ.continuous.comp continuous_snd).add
      ((continuous_fst.sub continuous_const).mul (ψ.continuous.comp continuous_snd))).add
      ((continuous_const.mul ((continuous_fst.sub continuous_const).pow 2)).div_const 2))
      |>.continuousOn
  · refine ⟨-(B : ℝ) * h t, ?_⟩
    intro r hr y
    have hr0 : 0 ≤ h r := sub_nonneg.mpr hr.1
    have hrt : h r ≤ h t := sub_le_sub_right hr.2 _
    have hy : -(B : ℝ) ≤ ψ y := (abs_le.mp (hB y)).1
    change -(B : ℝ) * h t ≤ φ y + h r * ψ y + C * (h r)^2 / 2
    nlinarith only [hφ y, mul_le_mul_of_nonneg_left hy hr0,
      mul_le_mul_of_nonneg_left hrt B.coe_nonneg, mul_nonneg C.coe_nonneg (sq_nonneg (h r))]
  · intro r _ y
    have h' : HasDerivAt h 1 r := (hasDerivAt_id r).sub_const (a : ℝ)
    change HasDerivWithinAt (fun z => φ y + h z * ψ y + C * (h z)^2 / 2) _ _ r
    apply HasDerivAt.hasDerivWithinAt
    convert (((h'.mul_const (ψ y)).const_add (φ y)).add
      (((h'.pow 2).const_mul (C : ℝ)).div_const 2)) using 1
    dsimp [δ]
    ring
  · intro r hr y
    have hv : (V r).lift y = φ.lift y + h r • ψ.lift y +
        ContMDiffMap.const ((C : ℝ) * (h r)^2 / 2) := by ext; rfl
    rw [driftedHeatOperator_eq_weightedLift, hv, weightedLaplacian_add, weightedLaplacian_const,
      add_zero, weightedLaplacian_add, weightedLaplacian_const_smul,
      ← driftedHeatOperator_eq_weightedLift, ← driftedHeatOperator_eq_weightedLift]
    change ψ y + h r * driftedHeatOperator g f ψ y ≤ ψ y + C * h r
    rw [mul_comm (C : ℝ)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC y))
      (sub_nonneg.mpr hr.1.le))
  · intro y
    change φ y ≤ φ y + h (a : ℝ) * ψ y + C * (h (a : ℝ))^2 / 2
    simp [h]

end BryantOrbifold

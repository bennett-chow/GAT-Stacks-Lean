/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyHeatEscape
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.StationaryOverlap
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScalarDichotomy
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz

/-! # Potential escape of heat-center balls on the original steady soliton -/
noncomputable section
open Set Filter MeasureTheory Function Metric Manifold Bamler Topology TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.SphericalEnd

/-- An upper bound on integrals of smooth compact minorants of `exp(-f/2)`
bounds the whole open sublevel probability. The argument uses compact inner
regularity and test cutoffs, so it works on the smooth and orbifold sources. -/
theorem measure_potential_sublevel_le {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X)
    (f : X → ℝ) (hf : Continuous f) {sm : (X → ℝ) → Prop}
    (hcut : ∀ K U : Set X, IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)
    (hscale : ∀ a : ℝ, ∀ φ : X → ℝ, sm φ → sm (fun y => a * φ y))
    (A : ℝ) (hh : ∀ φ : X → ℝ, sm φ → Continuous φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ Real.exp (-(1 / 2 : ℝ) * f x)) →
        ∫ y, φ y ∂(μ : Measure X) ≤ A) (b : ℝ) :
    (μ : Measure X) {x | f x < b} ≤ ENNReal.ofReal (A / Real.exp (-(1 / 2 : ℝ) * b)) := by
  let U := {x | f x < b}
  have hU : IsOpen U := isOpen_lt hf continuous_const
  apply le_of_forall_lt
  intro w hw
  obtain ⟨K,hKU,hK,hwK⟩ := hU.exists_lt_isCompact hw
  obtain ⟨φ,hφ,hc,hs,heq,hsub,h01⟩ := hcut K U hK hU hKU
  let k := Real.exp (-(1 / 2 : ℝ) * b)
  have hk : 0 < k := Real.exp_pos _
  have hl := hh (fun y => k * φ y) (hscale k φ hφ) (continuous_const.mul hc) (hs.mul_left)
    (fun y => mul_nonneg hk.le (h01 y).1) (by
      intro y
      by_cases hy : y ∈ support φ
      · have hfy : f y < b := hsub hy
        have hu : k ≤ Real.exp (-(1 / 2 : ℝ) * f y) := Real.exp_le_exp.mpr (by linarith)
        exact (mul_le_of_le_one_right hk.le (h01 y).2).trans hu
      · rw [notMem_support.mp hy,mul_zero]
        exact (Real.exp_pos _).le)
  rw [integral_const_mul] at hl
  have hm : (μ : Measure X) K ≤ ENNReal.ofReal (∫ y, φ y ∂(μ : Measure X)) :=
    (hc.integrable_of_hasCompactSupport hs).measure_le_integral
      (Eventually.of_forall fun y => (h01 y).1) (fun x hx => (heq hx).ge)
  exact hwK.trans_le (hm.trans (ENNReal.ofReal_le_ofReal ((le_div_iff₀ hk).mpr (by linarith))))

universe u v
variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : MetricFlow.{v} (Iio (0 : ℝ))} (e : SliceCoordinates X G) (f : X → ℝ)

/-- A lower bound for the heights of every point at parabolic distance
from any actual H-center. The pole may vary freely. -/
theorem lower_height_at_heat_center_ball (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (p : X)
    {H : ℝ≥0} (hH : 0 < H) {B : ℝ} (hB : 0 < B)
    (hlip : ∀ y z, |f y - f z| ≤ B * dist (e (pastSliceTime t s) y) (e (pastSliceTime t s) z))
    (htail : ∀ b : ℝ, (backwardProbabilityIn e t p s : Measure X) {y | f y < b} ≤
      ENNReal.ofReal (Real.exp (-(B ^ 2 / 4) * ((t : ℝ) - s)) * Real.exp (-(1 / 2 : ℝ) * f p) /
        Real.exp (-(1 / 2 : ℝ) * b)))
    (z : G.Slice (pastSliceTime t s)) (hz : G.IsHCenter H (pastSliceTime t s) t s.property.le
      (e t p) z) {D : ℝ} (y : X)
    (hy : dist (e (pastSliceTime t s) y) z ≤ D * Real.sqrt ((t : ℝ) - s)) :
    f p + (B ^ 2 / 2) * ((t : ℝ) - s) -
      B * (8 * Real.sqrt H + D) * Real.sqrt ((t : ℝ) - s) - 2 * Real.log 2 < f y := by
  let a := pastSliceTime t s
  let z' := (e a).symm z
  let τ := (t : ℝ) - s
  let r := Real.sqrt (64 * ((H : ℝ) * τ))
  have ht : 0 < τ := sub_pos.mpr s.property
  have hr : r = 8 * Real.sqrt H * Real.sqrt τ := by
    dsimp only [r]
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_mul H.coe_nonneg]
    norm_num
    ring
  have hsub : centerBallIn e H t s z ⊆ {q | f q < f z' + B*r} := by
    intro q hq
    have h := (le_abs_self _).trans (hlip q z')
    change dist (e a q) z < r at hq
    change f q - f z' ≤ B * dist (e a q) (e a ((e a).symm z)) at h
    rw [(e a).apply_symm_apply] at h
    exact lt_of_le_of_lt (sub_le_iff_le_add.mp h) (by nlinarith only [mul_lt_mul_of_pos_left hq hB])
  have half := (half_lt_backwardProbabilityIn_centerBall e t p hH s z hz).trans_le
    ((measure_mono hsub).trans (htail _))
  rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)] at half
  rw [← Real.exp_add, ← Real.exp_sub] at half
  have hh := Real.log_lt_log (by norm_num : (0:ℝ) < 1 / 2) half
  rw [Real.log_exp,Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub] at hh
  have hd := (le_abs_self _).trans (hlip z' y)
  change f z' - f y ≤ B * dist (e a ((e a).symm z)) (e a y) at hd
  rw [(e a).apply_symm_apply,dist_comm] at hd
  have hdist := hd.trans (mul_le_mul_of_nonneg_left hy hB.le)
  rw [hr] at hh
  dsimp only [τ] at hh
  linarith only [hh,hdist]

end BryantBlueprint.SphericalEnd

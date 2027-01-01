/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.TransverseProjection
import RicciFlow.MeasureTheory.WassersteinOne.TransverseContinuity
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Translation rigidity for barycenter-preserving contractive Euclidean kernels -/
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace MeasureTheory.ProbabilityMeasure
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V] [FiniteDimensional ℝ V]

private theorem norm_exp_sub (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ ‖a - b‖ := by
  have h : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
      (Complex.exp (I * ((a-b : ℝ) : ℂ)) - 1) * Complex.exp ((b : ℂ) * I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

omit [SecondCountableTopology V] [CompleteSpace V] [FiniteDimensional ℝ V] in
/-- The first absolute moment is a Lipschitz constant for the characteristic function. -/
theorem lipschitzWith_charFun_of_firstMoment (μ : Measure V) [IsFiniteMeasure μ]
    (hi : Integrable (id : V → V) μ) (L : ℝ≥0) (hL : (∫ z, ‖z‖ ∂μ) ≤ L) :
    LipschitzWith L (charFun μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm, charFun_eq_integral_innerProbChar, charFun_eq_integral_innerProbChar,
    ← integral_sub ((BoundedContinuousFunction.innerProbChar a).integrable (μ := μ))
      ((BoundedContinuousFunction.innerProbChar b).integrable (μ := μ))]
  calc
    _ ≤ ∫ z, ‖z‖ * ‖a - b‖ ∂μ := by
      apply norm_integral_le_of_norm_le (hi.norm.mul_const _)
      apply Eventually.of_forall
      intro z
      have hh := norm_exp_sub ⟪z,a⟫ ⟪z,b⟫
      rw [← inner_sub_right] at hh
      exact hh.trans (norm_inner_le_norm z (a-b))
    _ = (∫ z, ‖z‖ ∂μ) * ‖a - b‖ := integral_mul_const _
      (fun z : V => ‖z‖)
    _ ≤ (L : ℝ) * dist a b := by rw [dist_eq_norm]; gcongr

/-- A Wasserstein-contractive kernel on an entire Euclidean space of dimension at least
two with the identity barycenter map and a uniform centered first moment is a convolution
kernel. Every row gives exactly the same law after subtracting its pole. -/
theorem centered_law_eq_of_barycenter_contraction (hd : 1 < Module.finrank ℝ V)
    (K : V → ProbabilityMeasure V) (hi : ∀ x, Integrable (id : V → V) (K x : Measure V))
    (hb : ∀ x, ∫ z, z ∂(K x : Measure V) = x)
    (hc : ∀ x y, wassersteinOnePrimal (K x) (K y) ≤ edist x y)
    (L : ℝ≥0) (hL : ∀ x, (∫ z, ‖z - x‖ ∂(K x : Measure V)) ≤ L) (x y : V) :
    (K x : Measure V).map (fun z => z - x) = (K y : Measure V).map (fun z => z - y) := by
  let ν (p : V) := (K p : Measure V).map (fun z => z - p)
  have hshift (p : V) : Measurable (fun z : V => z - p) := measurable_id.sub_const _
  have hith (p : V) : Integrable (id : V → V) (ν p) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable (hshift p).aemeasurable).mpr
      ((hi p).sub (integrable_const p))
  have hlip (p : V) : LipschitzWith L (charFun (ν p)) := by
    apply lipschitzWith_charFun_of_firstMoment (ν p) (hith p) L
    dsimp only [ν]
    rw [integral_map (hshift p).aemeasurable continuous_norm.aestronglyMeasurable]
    exact hL p
  apply Measure.ext_of_charFun
  funext u
  apply eq_at_all_poles_of_transverse hd (fun p => charFun (ν p)) L hlip _ x y u
  intro a b w hw
  rcases eq_or_ne a b with rfl | hne
  · rfl
  have hp := map_inner_eq_of_wassersteinOnePrimal_le_barycenter_dist
    (K a) (K b) (hi a) (hi b) (hb a) (hb b) (hc a b) hne w hw
  have hmu : ⟪w, b⟫ = ⟪w, a⟫ := sub_eq_zero.mp (by simpa only [inner_sub_right] using hw)
  have hreal (p : V) : (K p : Measure V).map (fun z => ⟪z - p, w⟫) =
      ((K p : Measure V).map (fun z => ⟪w,z⟫)).map (fun r => r - ⟪w,p⟫) := by
    rw [Measure.map_map (g := fun r : ℝ => r - ⟪w, p⟫) (f := fun z : V => ⟪w, z⟫)
      (by fun_prop) (by fun_prop)]
    congr 1
    funext z
    simp only [Function.comp_apply, real_inner_comm w, inner_sub_right]
  dsimp only [ν]
  rw [charFun_map_eq_charFun_map_inner_one (hshift a).aemeasurable,
    charFun_map_eq_charFun_map_inner_one (hshift b).aemeasurable, hreal a, hreal b, hp, hmu]

end MeasureTheory.ProbabilityMeasure

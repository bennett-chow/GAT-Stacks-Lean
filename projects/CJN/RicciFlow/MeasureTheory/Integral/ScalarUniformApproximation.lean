/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Scalar convergence on finite varying observations using the actual measurable
maps of weak measure convergence. Uniform approximation yields integrability,
vanishing L2 error, convergence of squared norms and bounded continuous testing.
This supplies no gradient or energy identification on a singular limit. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace MeasureTheory.FiniteMeasure

/-- Uniformly small scalar errors on finite varying spaces are small in L2
when the actual masses converge. -/
theorem tendsto_integral_sq_of_uniform_error
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (σ : ∀ n, FiniteMeasure (X n)) {m : ℝ≥0}
    (hm : Tendsto (fun n => (σ n).mass) atTop (𝓝 m))
    (u : ∀ n, X n → ℝ) (hu : ∀ n, AEStronglyMeasurable (u n) (σ n : Measure (X n)))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (herr : ∀ n, ∀ᵐ x ∂(σ n : Measure (X n)), |u n x| ≤ ε n) :
    (∀ n, Integrable (fun x => (u n x) ^ 2) (σ n : Measure (X n))) ∧
      Tendsto (fun n => ∫ x, (u n x) ^ 2 ∂(σ n : Measure (X n))) atTop (𝓝 0) := by
  have hpoint (n : ℕ) : ∀ᵐ x ∂(σ n : Measure (X n)), (u n x) ^ 2 ≤ (ε n) ^ 2 := by
    filter_upwards [herr n] with x hx
    exact sq_le_sq.mpr (hx.trans (le_abs_self _))
  have hi (n : ℕ) : Integrable (fun x => (u n x) ^ 2) (σ n : Measure (X n)) := by
    apply (integrable_const ((ε n) ^ 2)).mono' ((hu n).pow 2)
    simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_sq] using hpoint n
  refine ⟨hi, ?_⟩
  have hmass : Tendsto (fun n => ((σ n).mass : ℝ)) atTop (𝓝 (m : ℝ)) :=
    (NNReal.continuous_coe.tendsto m).comp hm
  have hlim : Tendsto (fun n => (ε n) ^ 2 * ((σ n).mass : ℝ)) atTop (𝓝 0) := by
    simpa using (hε.pow 2).mul hmass
  apply squeeze_zero (fun n => integral_nonneg (fun _ => sq_nonneg _)) _ hlim
  intro n
  calc
    _ ≤ ∫ _x, (ε n) ^ 2 ∂(σ n : Measure (X n)) :=
      integral_mono_ae (hi n) (integrable_const _) (hpoint n)
    _ = _ := by simp [Measure.real, ← ennreal_mass, mul_comm]

/-- Convergence through the same measurable approximation maps controls the
actual scalar integrals. Integrability is derived from the finite masses and
the almost-everywhere uniform error, rather than assumed by totalization. -/
theorem tendsto_integral_of_tendsto_map_of_uniform_error
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) {μ : FiniteMeasure Y}
    (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    (u : Y →ᵇ ℝ) (v : ∀ n, X n → ℝ)
    (hv : ∀ n, AEStronglyMeasurable (v n) (σ n : Measure (X n)))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (herr : ∀ n, ∀ᵐ x ∂(σ n : Measure (X n)), |v n x - u (F n x)| ≤ ε n) :
    (∀ n, Integrable (v n) (σ n : Measure (X n))) ∧
      Tendsto (fun n => ∫ x, v n x ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, u y ∂(μ : Measure Y))) := by
  have hi (n : ℕ) : Integrable (v n) (σ n : Measure (X n)) := by
    apply (integrable_const (‖u‖ + ε n)).mono' (hv n)
    filter_upwards [herr n] with x hx
    calc
      ‖v n x‖ ≤ ‖v n x - u (F n x)‖ + ‖u (F n x)‖ := norm_le_norm_sub_add _ _
      _ ≤ ε n + ‖u‖ := add_le_add hx (u.norm_coe_le_norm _)
      _ = _ := by ring
  have hu (n : ℕ) : Integrable (fun x => u (F n x)) (σ n : Measure (X n)) :=
    (u.integrable ((σ n).map (F n) : Measure Y)).comp_measurable (hF n)
  have hmass : Tendsto (fun n => ((σ n).mass : ℝ)) atTop (𝓝 (μ.mass : ℝ)) := by
    have hh := (NNReal.continuous_coe.tendsto μ.mass).comp hμ.mass
    simpa only [mass, map_apply _ (hF _) MeasurableSet.univ, preimage_univ,
      Function.comp_def] using hh
  have hbound (n : ℕ) : |(∫ x, v n x ∂(σ n : Measure (X n))) -
      ∫ x, u (F n x) ∂(σ n : Measure (X n))| ≤ ε n * ((σ n).mass : ℝ) := by
    rw [← integral_sub (hi n) (hu n)]
    have hb := norm_integral_le_of_norm_le_const (μ := (σ n : Measure (X n)))
      (f := fun x => v n x - u (F n x)) (C := ε n)
      (by simpa only [Real.norm_eq_abs] using herr n)
    simpa only [Real.norm_eq_abs, Measure.real, ← ennreal_mass, ENNReal.coe_toReal] using hb
  have hzero : Tendsto (fun n => (∫ x, v n x ∂(σ n : Measure (X n))) -
      ∫ x, u (F n x) ∂(σ n : Measure (X n))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => hbound n)
    simpa using hε.mul hmass
  have ht := tendsto_iff_forall_integral_tendsto.mp hμ u
  have ht' : Tendsto (fun n => ∫ x, u (F n x) ∂(σ n : Measure (X n))) atTop
      (𝓝 (∫ y, u y ∂(μ : Measure Y))) := by
    have hmap (n : ℕ) : (∫ y, u y ∂((σ n).map (F n) : Measure Y)) =
        ∫ x, u (F n x) ∂(σ n : Measure (X n)) :=
      integral_map (hF n).aemeasurable u.continuous.measurable.aestronglyMeasurable
    simpa only [hmap] using ht
  refine ⟨hi, ?_⟩
  simpa only [sub_add_cancel, zero_add] using hzero.add ht'

/-- A local uniform approximation through the measured-convergence maps gives
an actual L2 error tending to zero, with no separately assumed mass bound. -/
theorem tendsto_integral_sq_error_of_tendsto_map_of_uniform_error
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) {μ : FiniteMeasure Y}
    (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    (u : Y →ᵇ ℝ) (v : ∀ n, X n → ℝ)
    (hv : ∀ n, AEStronglyMeasurable (v n) (σ n : Measure (X n)))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (herr : ∀ n, ∀ᵐ x ∂(σ n : Measure (X n)), |v n x - u (F n x)| ≤ ε n) :
    (∀ n, Integrable (fun x => (v n x - u (F n x)) ^ 2) (σ n : Measure (X n))) ∧
      Tendsto (fun n => ∫ x, (v n x - u (F n x)) ^ 2 ∂(σ n : Measure (X n)))
        atTop (𝓝 0) := by
  have hm : Tendsto (fun n => (σ n).mass) atTop (𝓝 μ.mass) := by
    simpa only [mass, map_apply _ (hF _) MeasurableSet.univ, preimage_univ] using hμ.mass
  exact tendsto_integral_sq_of_uniform_error σ hm (fun n x => v n x - u (F n x))
    (fun n => (hv n).sub (u.continuous.measurable.comp (hF n)).aestronglyMeasurable)
    hε herr

/-- Scalar uniform approximation preserves the squared norms as well as the
actual scalar integral. This is the norm part of strong local L2 convergence
on the specified finite observation. -/
theorem tendsto_integral_square_of_tendsto_map_of_uniform_error
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) {μ : FiniteMeasure Y}
    (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    (u : Y →ᵇ ℝ) (v : ∀ n, X n → ℝ)
    (hv : ∀ n, AEStronglyMeasurable (v n) (σ n : Measure (X n)))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (herr : ∀ n, ∀ᵐ x ∂(σ n : Measure (X n)), |v n x - u (F n x)| ≤ ε n) :
    (∀ n, Integrable (fun x => (v n x) ^ 2) (σ n : Measure (X n))) ∧
      Tendsto (fun n => ∫ x, (v n x) ^ 2 ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, (u y) ^ 2 ∂(μ : Measure Y))) := by
  have herr' : ∀ n, ∀ᵐ x ∂(σ n : Measure (X n)),
      |(v n x) ^ 2 - (u (F n x)) ^ 2| ≤ ε n * (ε n + 2 * ‖u‖) := by
    intro n
    filter_upwards [herr n] with x hx
    have hε0 : 0 ≤ ε n := (abs_nonneg _).trans hx
    have hu : |u (F n x)| ≤ ‖u‖ := u.norm_coe_le_norm _
    have hv' : |v n x| ≤ ε n + ‖u‖ := by
      have hh := abs_add_le (v n x - u (F n x)) (u (F n x))
      rw [sub_add_cancel] at hh
      linarith only [hh, hx, hu]
    calc
      _ = |v n x - u (F n x)| * |v n x + u (F n x)| := by
        rw [← abs_mul]
        congr 1
        ring
      _ ≤ ε n * (ε n + 2 * ‖u‖) :=
        mul_le_mul hx ((abs_add_le _ _).trans (by linarith only [hv', hu])) (abs_nonneg _) hε0
  have he : Tendsto (fun n => ε n * (ε n + 2 * ‖u‖)) atTop (𝓝 0) := by
    simpa using hε.mul (hε.add_const (2 * ‖u‖))
  obtain ⟨hi, ht⟩ := tendsto_integral_of_tendsto_map_of_uniform_error σ F hF hμ (u * u)
    (fun n x => (v n x) ^ 2) (fun n => (hv n).pow 2) he
    (by simpa only [BoundedContinuousFunction.mul_apply, pow_two] using herr')
  refine ⟨hi, ?_⟩
  have heq : (∫ y, (u * u) y ∂(μ : Measure Y)) = ∫ y, (u y) ^ 2 ∂(μ : Measure Y) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by simp only [BoundedContinuousFunction.mul_apply, pow_two]
  rw [heq] at ht
  exact ht

/-- Weak scalar testing against bounded continuous functions follows from
uniform approximation through the same measured-convergence maps. -/
theorem tendsto_integral_mul_test_of_tendsto_map_of_uniform_error
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) {μ : FiniteMeasure Y}
    (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    (u ψ : Y →ᵇ ℝ) (v : ∀ n, X n → ℝ)
    (hv : ∀ n, AEStronglyMeasurable (v n) (σ n : Measure (X n)))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (herr : ∀ n, ∀ᵐ x ∂(σ n : Measure (X n)), |v n x - u (F n x)| ≤ ε n) :
    (∀ n, Integrable (fun x => v n x * ψ (F n x)) (σ n : Measure (X n))) ∧
      Tendsto (fun n => ∫ x, v n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, u y * ψ y ∂(μ : Measure Y))) := by
  have herr' : ∀ n, ∀ᵐ x ∂(σ n : Measure (X n)),
      |v n x * ψ (F n x) - u (F n x) * ψ (F n x)| ≤ ε n * ‖ψ‖ := by
    intro n
    filter_upwards [herr n] with x hx
    rw [← sub_mul, abs_mul]
    exact mul_le_mul hx (ψ.norm_coe_le_norm _) (abs_nonneg _)
      ((abs_nonneg _).trans hx)
  have he : Tendsto (fun n => ε n * ‖ψ‖) atTop (𝓝 0) := by
    simpa using hε.mul_const ‖ψ‖
  simpa only [BoundedContinuousFunction.mul_apply] using
    tendsto_integral_of_tendsto_map_of_uniform_error σ F hF hμ (u * ψ)
      (fun n x => v n x * ψ (F n x))
      (fun n => (hv n).mul (ψ.continuous.measurable.comp (hF n)).aestronglyMeasurable)
      he herr'

end MeasureTheory.FiniteMeasure

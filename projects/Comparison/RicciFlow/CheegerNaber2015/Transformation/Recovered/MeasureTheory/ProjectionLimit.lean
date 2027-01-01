/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.InnerProductSpace.ProjectionGram
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Order.Group.Lattice

/-! Canonical projection and gradient-length limits under averaged Gram control.
Source: CN15 published equations (3.102)--(3.104) and (3.117)--(3.118). -/
noncomputable section
open Finset
namespace MeasureTheory
open Filter
open scoped Topology ENNReal

/-- Averaged Gram and mixed errors, together with the orthogonal residual
length, control the full length and squared length on varying real inner-product
fibers. No measurability of the possibly rank-changing projection is assumed. -/
theorem tendsto_projection_norm_and_length_errors_zero
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {E : ∀ i, X i → Type*} [∀ i x, NormedAddCommGroup (E i x)]
    [∀ i x, InnerProductSpace ℝ (E i x)] [∀ i x, FiniteDimensional ℝ (E i x)]
    (μ : ∀ i, Measure (X i)) {n : ℕ}
    (u : ∀ i x, Fin n → E i x) (w : ∀ i x, E i x) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ i, ∀ᵐ x ∂μ i, ‖w i x‖ ≤ B)
    (hm : ∀ i a, AEMeasurable (fun x => inner ℝ (u i x a) (w i x)) (μ i))
    (hG : ∀ i a b, AEMeasurable (fun x => inner ℝ (u i x a) (u i x b)) (μ i))
    (hmzero : ∀ a, Tendsto
      (fun i => ∫⁻ x, ENNReal.ofReal |inner ℝ (u i x a) (w i x)| ∂μ i) atTop (𝓝 0))
    (hGzero : ∀ a b, Tendsto
      (fun i => ∫⁻ x, ENNReal.ofReal
        |inner ℝ (u i x a) (u i x b) - if a = b then 1 else 0| ∂μ i) atTop (𝓝 0))
    (hrzero : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |‖w i x - (Submodule.span ℝ (Set.range (u i x))).starProjection (w i x)‖ - 1|
        ∂μ i) atTop (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      ‖(Submodule.span ℝ (Set.range (u i x))).starProjection (w i x)‖ ∂μ i)
      atTop (𝓝 0) ∧
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖w i x‖ - 1| ∂μ i) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖w i x‖ ^ 2 - 1| ∂μ i) atTop (𝓝 0) := by
  classical
  let P (i : ℕ) (x : X i) :=
    (Submodule.span ℝ (Set.range (u i x))).starProjection (w i x)
  let m (i : ℕ) (x : X i) := ∑ a, |inner ℝ (u i x a) (w i x)|
  let G (i : ℕ) (x : X i) :=
    ∑ a, ∑ b, |inner ℝ (u i x a) (u i x b) - if a = b then 1 else 0|
  let Q (i : ℕ) (x : X i) := ENNReal.ofReal (2 * m i x + 2 * (n : ℝ) * B * G i x)
  have hm0 (i : ℕ) (x : X i) : 0 ≤ m i x :=
    sum_nonneg fun _ _ => abs_nonneg _
  have hG0 (i : ℕ) (x : X i) : 0 ≤ G i x :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hQm (i : ℕ) : AEMeasurable (Q i) (μ i) := by
    apply AEMeasurable.ennreal_ofReal
    apply AEMeasurable.add
    · exact (Finset.aemeasurable_fun_sum Finset.univ fun a _ => (hm i a).abs).const_mul 2
    · exact (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
        Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
          ((hG i a b).sub_const (if a = b then 1 else 0)).abs).const_mul _
  have hQint (i : ℕ) : (∫⁻ x, Q i x ∂μ i) =
      2 * ∑ a, ∫⁻ x, ENNReal.ofReal |inner ℝ (u i x a) (w i x)| ∂μ i +
      ENNReal.ofReal (2 * (n : ℝ) * B) * ∑ a, ∑ b, ∫⁻ x, ENNReal.ofReal
        |inner ℝ (u i x a) (u i x b) - if a = b then 1 else 0| ∂μ i := by
    have hpoint (x : X i) : Q i x =
        2 * ∑ a, ENNReal.ofReal |inner ℝ (u i x a) (w i x)| +
        ENNReal.ofReal (2 * (n : ℝ) * B) * ∑ a, ∑ b, ENNReal.ofReal
          |inner ℝ (u i x a) (u i x b) - if a = b then 1 else 0| := by
      change ENNReal.ofReal (2 * m i x + (2 * (n : ℝ) * B) * G i x) = _
      rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (hm0 i x))
        (mul_nonneg (show 0 ≤ 2 * (n : ℝ) * B by positivity) (hG0 i x)),
        ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
        ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * (n : ℝ) * B by positivity),
        ENNReal.ofReal_ofNat]
      dsimp only [m, G]
      congr 1 <;> congr 1
      · exact ENNReal.ofReal_sum_of_nonneg fun a _ => abs_nonneg _
      · rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => sum_nonneg fun b _ => abs_nonneg _)]
        congr 1
        funext a
        exact ENNReal.ofReal_sum_of_nonneg fun b _ => abs_nonneg _
    simp_rw [hpoint]
    rw [lintegral_add_left' (by fun_prop), lintegral_const_mul' _ _ (by norm_num),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum' _ (fun a _ => (hm i a).abs.ennreal_ofReal),
      lintegral_finsetSum' _ (fun a _ =>
        Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
          ((hG i a b).sub_const (if a = b then 1 else 0)).abs.ennreal_ofReal)]
    congr 2
    apply Finset.sum_congr rfl
    intro a _
    exact lintegral_finsetSum' _ fun b _ =>
      ((hG i a b).sub_const (if a = b then 1 else 0)).abs.ennreal_ofReal
  have hQzero : Tendsto (fun i => ∫⁻ x, Q i x ∂μ i) atTop (𝓝 0) := by
    simp_rw [hQint]
    have h1 := tendsto_finsetSum Finset.univ fun a _ => hmzero a
    have h2 := tendsto_finsetSum Finset.univ fun a _ =>
      tendsto_finsetSum Finset.univ fun b _ => hGzero a b
    simp only [sum_const_zero] at h1 h2
    simpa only [mul_zero, add_zero] using
      (ENNReal.Tendsto.const_mul h1 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))).add
        (ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top))
  have hproj (i : ℕ) : ∀ᵐ x ∂μ i, ENNReal.ofReal ‖P i x‖ ≤ Q i x := by
    filter_upwards [hw i] with x hx
    apply ENNReal.ofReal_le_ofReal
    apply (Submodule.norm_starProjection_span_le_gram_error (u i x) (w i x)).trans
    change 2 * m i x + (2 * (n : ℝ) * ‖w i x‖) * G i x ≤
      2 * m i x + (2 * (n : ℝ) * B) * G i x
    gcongr
  have hpzero : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal ‖P i x‖ ∂μ i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hQzero
      (fun _ => bot_le) (fun i => lintegral_mono_ae (hproj i))
  have hlength (i : ℕ) : (∫⁻ x, ENNReal.ofReal |‖w i x‖ - 1| ∂μ i) ≤
      (∫⁻ x, ENNReal.ofReal |‖w i x - P i x‖ - 1| ∂μ i) + ∫⁻ x, Q i x ∂μ i := by
    rw [← lintegral_add_right' _ (hQm i)]
    apply lintegral_mono_ae
    filter_upwards [hproj i] with x hx
    have hn : |‖w i x‖ - ‖w i x - P i x‖| ≤ ‖P i x‖ := by
      convert abs_norm_sub_norm_le (w i x) (w i x - P i x) using 1
      congr 1
      abel
    have hh : |‖w i x‖ - 1| ≤ |‖w i x - P i x‖ - 1| + ‖P i x‖ := by
      have ht := abs_sub_le ‖w i x‖ ‖w i x - P i x‖ 1
      linarith
    calc
      _ ≤ ENNReal.ofReal (|‖w i x - P i x‖ - 1| + ‖P i x‖) :=
        ENNReal.ofReal_le_ofReal hh
      _ = _ := ENNReal.ofReal_add (abs_nonneg _) (norm_nonneg _)
      _ ≤ _ := add_le_add le_rfl hx
  have hlzero : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖w i x‖ - 1| ∂μ i)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun i => (∫⁻ x, ENNReal.ofReal |‖w i x - P i x‖ - 1| ∂μ i) +
        ∫⁻ x, Q i x ∂μ i) atTop (𝓝 0) from by
          simpa only [add_zero] using hrzero.add hQzero)
      (fun _ => bot_le) hlength
  refine ⟨hpzero, hlzero, ?_⟩
  have hsq (i : ℕ) : (∫⁻ x, ENNReal.ofReal |‖w i x‖ ^ 2 - 1| ∂μ i) ≤
      ENNReal.ofReal (B + 1) * ∫⁻ x, ENNReal.ofReal |‖w i x‖ - 1| ∂μ i := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hw i] with x hx
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      |‖w i x‖ ^ 2 - 1| = (‖w i x‖ + 1) * |‖w i x‖ - 1| := by
        rw [show ‖w i x‖ ^ 2 - 1 = (‖w i x‖ + 1) * (‖w i x‖ - 1) by ring,
          abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add hx le_rfl) (abs_nonneg _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun i => ENNReal.ofReal (B + 1) *
      ∫⁻ x, ENNReal.ofReal |‖w i x‖ - 1| ∂μ i) atTop (𝓝 0) from by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul hlzero (Or.inr ENNReal.ofReal_ne_top))
    (fun _ => bot_le) hsq

end MeasureTheory

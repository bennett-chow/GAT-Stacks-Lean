/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Measure.FiniteLipschitzConvergence
import RicciFlow.MeasureTheory.Integral.MapTestTransport

/-! Weak finite measures and actual scalar L2 testing are invariant under
uniformly close measurable approximation maps. Joint laws converge to the
diagonal law; this controls all bounded continuous test discrepancies.
No equivalence of unrelated GH approximation choices is presumed. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace MeasureTheory.FiniteMeasure

/-- Uniformly close measurable maps have the same weak finite-measure limit.
The total-mass bound is derived from the original weak convergence. -/
theorem tendsto_map_of_uniform_dist
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F G : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    {μ : FiniteMeasure Y} (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ n, ∀ᵐ x ∂(σ n : Measure (X n)), dist (F n x) (G n x) ≤ δ n) :
    Tendsto (fun n => (σ n).map (G n)) atTop (𝓝 μ) := by
  have hm : Tendsto (fun n => (σ n).mass) atTop (𝓝 μ.mass) := by
    simpa only [mass, map_apply _ (hF _) MeasurableSet.univ, preimage_univ] using hμ.mass
  have hm' : Tendsto (fun n => ((σ n).mass : ℝ)) atTop (𝓝 (μ.mass : ℝ)) :=
    (NNReal.continuous_coe.tendsto μ.mass).comp hm
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hm').bddAbove
  have hb (n : ℕ) : (∫ _x : X n, |(1 : ℝ)| ∂(σ n : Measure (X n))) ≤ C := by
    simpa only [abs_one, integral_const, Measure.real, ← ennreal_mass,
      ENNReal.coe_toReal, smul_eq_mul, mul_one] using hC (mem_range_self n)
  apply tendsto_of_mass_and_lipschitz_tests
  · simpa only [mass, map_apply _ (hG _) MeasurableSet.univ, preimage_univ] using hm
  · intro ψ hψ
    have he := tendsto_integral_mul_test_sub_of_uniform_dist
      (fun n => (σ n : Measure (X n))) (fun _ _ => (1 : ℝ))
      (fun _ => integrable_const _) hb F G hF hG hδ hclose ψ hψ.choose_spec.uniformContinuous
    have hmap (P : ∀ n, X n → Y) (hP : ∀ n, Measurable (P n)) (n : ℕ) :
        (∫ y, ψ y ∂((σ n).map (P n) : Measure Y)) =
          ∫ x, ψ (P n x) ∂(σ n : Measure (X n)) :=
      integral_map (hP n).aemeasurable ψ.continuous.measurable.aestronglyMeasurable
    have ht := tendsto_iff_forall_integral_tendsto.mp hμ ψ
    simp only [one_mul] at he
    simp only [hmap F hF] at ht
    have hg : Tendsto (fun n => ∫ x, ψ (G n x) ∂(σ n : Measure (X n))) atTop
        (𝓝 (∫ y, ψ y ∂(μ : Measure Y))) := by
      simpa only [sub_add_cancel, zero_add] using he.2.2.add ht
    simpa only [hmap G hG] using hg

end MeasureTheory.FiniteMeasure


namespace MeasureTheory.FiniteMeasure

/-- The actual joint laws of two uniformly close maps converge to the diagonal
law. This retains the original source measures and the actual pair of maps. -/
theorem tendsto_map_pair_of_uniform_dist
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [Nonempty Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F G : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    {μ : FiniteMeasure Y} (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ n, ∀ᵐ x ∂(σ n : Measure (X n)), dist (F n x) (G n x) ≤ δ n) :
    Tendsto (fun n => (σ n).map (fun x => (F n x, G n x))) atTop
      (𝓝 (μ.map (fun y => (y, y)))) := by
  have hc : Continuous (fun y : Y => (y, y)) := continuous_id.prodMk continuous_id
  have hm (n : ℕ) : ((σ n).map (F n)).map (fun y => (y, y)) =
      (σ n).map (fun x => (F n x, F n x)) := by
    apply toMeasure_injective
    simp only [toMeasure_map, Measure.map_map hc.measurable (hF n), Function.comp_def]
  have hd := tendsto_map_of_tendsto_of_continuous _ _ hμ hc
  simp only [hm] at hd
  apply tendsto_map_of_uniform_dist σ (fun n x => (F n x, F n x))
    (fun n x => (F n x, G n x)) (fun n => (hF n).prodMk (hF n))
    (fun n => (hF n).prodMk (hG n)) hd hδ
  intro n
  filter_upwards [hclose n] with x hx
  simpa only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)] using hx

/-- Every bounded continuous test has vanishing actual L2 discrepancy under
uniformly close approximation maps. Uniform continuity is not required: the
joint weak law supplies the missing control away from compact sets. -/
theorem tendsto_integral_sq_test_sub_of_uniform_dist
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [Nonempty Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F G : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    {μ : FiniteMeasure Y} (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ n, ∀ᵐ x ∂(σ n : Measure (X n)), dist (F n x) (G n x) ≤ δ n)
    (ψ : Y →ᵇ ℝ) :
    (∀ n, Integrable (fun x => (ψ (G n x) - ψ (F n x)) ^ 2) (σ n : Measure (X n))) ∧
      Tendsto (fun n => ∫ x, (ψ (G n x) - ψ (F n x)) ^ 2 ∂(σ n : Measure (X n)))
        atTop (𝓝 0) := by
  let d : (Y × Y) →ᵇ ℝ :=
    ψ.compContinuous ⟨Prod.snd, continuous_snd⟩ - ψ.compContinuous ⟨Prod.fst, continuous_fst⟩
  have hj := tendsto_map_pair_of_uniform_dist σ F G hF hG hμ hδ hclose
  have ht := tendsto_iff_forall_integral_tendsto.mp hj (d * d)
  have hm (n : ℕ) : (∫ y, (d * d) y ∂((σ n).map (fun x => (F n x, G n x)) :
      Measure (Y × Y))) =
      ∫ x, (ψ (G n x) - ψ (F n x)) ^ 2 ∂(σ n : Measure (X n)) := by
    rw [toMeasure_map, integral_map ((hF n).prodMk (hG n)).aemeasurable
      (d * d).continuous.measurable.aestronglyMeasurable]
    simp only [d, BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.sub_apply,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, pow_two]
  have hlim : (∫ y, (d * d) y ∂(μ.map (fun y => (y, y)) : Measure (Y × Y))) = 0 := by
    have hdiag : Measurable (fun y : Y => (y, y)) := measurable_id.prodMk measurable_id
    rw [toMeasure_map, integral_map hdiag.aemeasurable
      (d * d).continuous.measurable.aestronglyMeasurable]
    simp only [d, BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.sub_apply,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, sub_self,
      mul_zero, integral_zero]
  refine ⟨?_, by simpa only [hm, hlim] using ht⟩
  intro n
  have hi := ((d * d).integrable
    ((σ n).map (fun x => (F n x, G n x)) : Measure (Y × Y))).comp_measurable
    ((hF n).prodMk (hG n))
  simpa only [d, BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.sub_apply,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, Function.comp_def,
    pow_two] using hi

end MeasureTheory.FiniteMeasure

namespace MeasureTheory.FiniteMeasure

/-- An L2-bounded scalar family has the same weak test limit through uniformly
close measurable approximation maps. Tests may be any bounded continuous
function; the joint weak laws derive their L2 discrepancy. -/
theorem tendsto_integral_mul_test_of_uniform_dist
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [Nonempty Y]
    (σ : ∀ n, FiniteMeasure (X n)) (F G : ∀ n, X n → Y)
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    {μ : FiniteMeasure Y} (hμ : Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 μ))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ n, ∀ᵐ x ∂(σ n : Measure (X n)), dist (F n x) (G n x) ≤ δ n)
    (f : ∀ n, X n → ℝ) (hf : ∀ n, MemLp (f n) 2 (σ n : Measure (X n)))
    {C : ℝ} (hbound : ∀ n, (∫ x, f n x ^ 2 ∂(σ n : Measure (X n))) ≤ C)
    (ψ : Y →ᵇ ℝ) {a : ℝ}
    (hknown : Tendsto (fun n => ∫ x, f n x * ψ (F n x) ∂(σ n : Measure (X n)))
      atTop (𝓝 a)) :
    (∀ n, Integrable (fun x => f n x * ψ (G n x)) (σ n : Measure (X n))) ∧
      Tendsto (fun n => ∫ x, f n x * ψ (G n x) ∂(σ n : Measure (X n)))
        atTop (𝓝 a) := by
  have hp (P : ∀ n, X n → Y) (hP : ∀ n, Measurable (P n)) (n : ℕ) :
      MemLp (fun x => ψ (P n x)) 2 (σ n : Measure (X n)) :=
    MemLp.of_bound (ψ.continuous.measurable.comp (hP n)).aestronglyMeasurable ‖ψ‖
      (Eventually.of_forall fun x => ψ.norm_coe_le_norm _)
  have hi (P : ∀ n, X n → Y) (hP : ∀ n, Measurable (P n)) (n : ℕ) :
      Integrable (fun x => f n x * ψ (P n x)) (σ n : Measure (X n)) :=
    memLp_one_iff_integrable.mp ((hf n).mul (hp P hP n))
  have he := (tendsto_integral_sq_test_sub_of_uniform_dist σ F G hF hG hμ hδ hclose ψ).2
  have hz : Tendsto (fun n => Real.sqrt C *
      Real.sqrt (∫ x, (ψ (G n x) - ψ (F n x)) ^ 2 ∂(σ n : Measure (X n))))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, Function.comp_def] using
      ((Real.continuous_sqrt.tendsto 0).comp he).const_mul (Real.sqrt C)
  have hd : Tendsto (fun n => (∫ x, f n x * ψ (G n x) ∂(σ n : Measure (X n))) -
      ∫ x, f n x * ψ (F n x) ∂(σ n : Measure (X n))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) hz
    rw [Real.norm_eq_abs, ← integral_sub (hi G hG n) (hi F hF n)]
    simp_rw [← mul_sub]
    exact (abs_integral_le_integral_abs.trans
      (integral_abs_mul_le_sqrt_integral_sq (hf n) ((hp G hG n).sub (hp F hF n)))).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hbound n)) (Real.sqrt_nonneg _))
  exact ⟨hi G hG, by simpa only [sub_add_cancel, zero_add] using hd.add hknown⟩

end MeasureTheory.FiniteMeasure

/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingIntegrals
import CheegerColdingNaber.MeasureTheory.MeanSquareCompactness
import Mathlib.MeasureTheory.Function.L2Space

/-! Canonical L2 limits of compact-realization approximants. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace MeasureTheory

private theorem integral_pair_sq_le (X : Type*) [MeasurableSpace X] (μ : Measure X)
    (a b c : X → ℝ) (ha : AEMeasurable a μ) (hc : AEMeasurable c μ) :
    (∫⁻ x, ‖a x - b x‖ₑ ^ 2 ∂μ) ≤
      2 * ∫⁻ x, ‖a x - c x‖ₑ ^ 2 ∂μ + 2 * ∫⁻ x, ‖b x - c x‖ₑ ^ 2 ∂μ := by
  have heq (t : ℝ) : ‖t‖ₑ ^ 2 = ENNReal.ofReal (t ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have hp (x : X) : ‖a x - b x‖ₑ ^ 2 ≤
      2 * ‖a x - c x‖ₑ ^ 2 + 2 * ‖b x - c x‖ₑ ^ 2 := by
    have h : (a x - b x) ^ 2 ≤ 2 * (a x - c x) ^ 2 + 2 * (b x - c x) ^ 2 := by
      nlinarith [sq_nonneg ((a x - c x) + (b x - c x))]
    simp only [heq]
    convert ENNReal.ofReal_le_ofReal h using 1
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  apply (lintegral_mono hp).trans_eq
  have ha' : AEMeasurable (fun x => 2 * ‖a x - c x‖ₑ ^ 2) μ := by
    simpa only [Pi.sub_apply] using! (((ha.sub hc).enorm.pow_const 2).const_mul 2)
  rw [lintegral_add_left' ha']
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]

private theorem l2_norm_sub_sq (X : Type*) [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖ₑ ^ 2 = ∫⁻ x, ‖f x - g x‖ₑ ^ 2 ∂μ := by
  rw [← hf.toLp_sub hg, Lp.enorm_toLp]
  simpa only [ENNReal.coe_ofNat, ENNReal.rpow_two, NNReal.coe_ofNat, Pi.sub_apply] using!
    eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := (2 : ℝ≥0)) (by norm_num)
      (hf.sub hg).aestronglyMeasurable

/-- Weak convergence of the actual pushed probabilities transfers the original
approximation errors to squared distances between fixed ambient limits. -/
theorem integral_sq_sub_limits_le_of_mean_square_approximants
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, ProbabilityMeasure (X i))
    {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, X i → Z) (he : ∀ i, AEMeasurable (e i) (μ i : Measure (X i)))
    {ν : ProbabilityMeasure Z} (hμ : Tendsto (fun i => (μ i).map (e i)) atTop (𝓝 ν))
    (f : ∀ i, X i → ℝ) (hf : ∀ i, AEMeasurable (f i) (μ i : Measure (X i)))
    (A : ℕ → ℕ → Z → ℝ) (G : ℕ → Z → ℝ) (hG : ∀ m, Continuous (G m))
    (ht : ∀ m, TendstoUniformly (fun i => A i m) (G m) atTop)
    {δ : ℕ → ℝ} (hδ : ∀ m, 0 ≤ δ m)
    (herr : ∀ i m, (∫⁻ x, ‖f i x - A i m (e i x)‖ₑ ^ 2 ∂(μ i : Measure (X i))) ≤
      ENNReal.ofReal (δ m)) (m n : ℕ) :
    (∫ z, (G m z - G n z) ^ 2 ∂(ν : Measure Z)) ≤ 4 * δ m + 4 * δ n := by
  let H : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => (G m z - G n z) ^ 2, ((hG m).sub (hG n)).pow 2⟩
  have hmap (i : ℕ) : (∫ z, H z ∂((μ i).map (e i) : Measure Z)) =
      ∫ x, H (e i x) ∂(μ i : Measure (X i)) :=
    integral_map (he i) H.continuous.measurable.aestronglyMeasurable
  have hconv : Tendsto (fun i => ∫ x, H (e i x) ∂(μ i : Measure (X i))) atTop
      (𝓝 (∫ z, H z ∂(ν : Measure Z))) := by
    simpa only [hmap] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ H
  have hm0 := hδ m
  have hn0 := hδ n
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := Real.sqrt (ε / 8)
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hηsq : η ^ 2 = ε / 8 := Real.sq_sqrt (by positivity)
  have htwo (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      2 * ENNReal.ofReal u + 2 * ENNReal.ofReal v = ENNReal.ofReal (2 * u + 2 * v) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have heq (t : ℝ) : ‖t‖ₑ ^ 2 = ENNReal.ofReal (t ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  apply le_of_tendsto hconv
  filter_upwards [Metric.tendstoUniformly_iff.mp (ht m) η hη,
    Metric.tendstoUniformly_iff.mp (ht n) η hη] with i him hin
  have hpert (k : ℕ) (hk : ∀ z, dist (G k z) (A i k z) < η) :
      (∫⁻ x, ‖f i x - G k (e i x)‖ₑ ^ 2 ∂(μ i : Measure (X i))) ≤
        ENNReal.ofReal (2 * δ k + 2 * η ^ 2) := by
    have h := lintegral_enorm_sub_sq_le_of_uniform_difference (μ i : Measure (X i))
      (f i) (fun x => A i k (e i x)) (fun x => G k (e i x)) hη.le
      (fun x => by simpa only [Real.dist_eq, abs_sub_comm] using (hk (e i x)).le)
    exact h.trans ((add_le_add (mul_le_mul' le_rfl (herr i k)) le_rfl).trans_eq
      (htwo (δ k) (η ^ 2) (hδ k) (sq_nonneg _)))
  have hp := integral_pair_sq_le (X i) (μ i : Measure (X i))
    (fun x => G m (e i x)) (fun x => G n (e i x)) (f i)
    ((hG m).measurable.comp_aemeasurable (he i)) (hf i)
  have hrev (a b : ℝ) : ‖a - b‖ₑ = ‖b - a‖ₑ := by
    rw [show a - b = -(b - a) by ring, enorm_neg]
  simp_rw [hrev (G m _) (f i _), hrev (G n _) (f i _)] at hp
  have hp' : (∫⁻ x, ‖G m (e i x) - G n (e i x)‖ₑ ^ 2 ∂(μ i : Measure (X i))) ≤
      ENNReal.ofReal (4 * δ m + 4 * δ n + ε) := by
    apply hp.trans
    apply (add_le_add (mul_le_mul' le_rfl (hpert m him))
      (mul_le_mul' le_rfl (hpert n hin))).trans_eq
    rw [htwo _ _ (by positivity) (by positivity)]
    congr 1
    rw [hηsq]
    ring
  have hI : Integrable (fun x => H (e i x)) (μ i : Measure (X i)) :=
    (H.integrable ((μ i).map (e i) : Measure Z)).comp_aemeasurable (he i)
  have hb : ENNReal.ofReal (∫ x, H (e i x) ∂(μ i : Measure (X i))) ≤
      ENNReal.ofReal (4 * δ m + 4 * δ n + ε) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall fun x => show 0 ≤ H (e i x) from sq_nonneg _)]
    change (∫⁻ x, ENNReal.ofReal ((G m (e i x) - G n (e i x)) ^ 2)
      ∂(μ i : Measure (X i))) ≤ _
    simpa only [heq] using hp'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb


/-- Continuous approximants whose squared pairwise errors tend to zero converge
in the canonical complete L2 space. The limit is an actual Mathlib Lp element. -/
theorem exists_Lp_limit_of_integral_sq_sub_le
    {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : ProbabilityMeasure Z) (G : ℕ → Z → ℝ) (hG : ∀ m, Continuous (G m))
    {B : ℝ} (hB : ∀ m z, |G m z| ≤ B) {δ : ℕ → ℝ}
    (hδ : ∀ m, 0 ≤ δ m) (hδlim : Tendsto δ atTop (𝓝 0))
    (hpair : ∀ m n, (∫ z, (G m z - G n z) ^ 2 ∂(ν : Measure Z)) ≤ 4 * δ m + 4 * δ n) :
    ∃ F : Lp ℝ 2 (ν : Measure Z),
      Tendsto (fun m => eLpNorm (fun z => G m z - F z) 2 (ν : Measure Z)) atTop (𝓝 0) := by
  have hmem (m : ℕ) : MemLp (G m) 2 (ν : Measure Z) :=
    MemLp.of_bound (hG m).aestronglyMeasurable B
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hB m z)
  let u := fun m => (hmem m).toLp (G m)
  have hnorm (m n : ℕ) : ‖u m - u n‖ ^ 2 ≤ 4 * δ m + 4 * δ n := by
    have hm0 := hδ m
    have hn0 := hδ n
    let H : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun z => (G m z - G n z) ^ 2, ((hG m).sub (hG n)).pow 2⟩
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    calc
      ENNReal.ofReal (‖u m - u n‖ ^ 2) = ‖u m - u n‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ = ∫⁻ z, ‖G m z - G n z‖ₑ ^ 2 ∂(ν : Measure Z) :=
        l2_norm_sub_sq Z (ν : Measure Z) (G m) (G n) (hmem m) (hmem n)
      _ = ENNReal.ofReal (∫ z, (G m z - G n z) ^ 2 ∂(ν : Measure Z)) := by
        have hI : Integrable (fun z => (G m z - G n z) ^ 2) (ν : Measure Z) :=
          H.integrable (ν : Measure Z)
        rw [ofReal_integral_eq_lintegral_ofReal hI
          (Eventually.of_forall fun z => sq_nonneg (G m z - G n z))]
        apply lintegral_congr
        intro z
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hpair m n)
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hs : ∀ᶠ m in atTop, δ m < ε ^ 2 / 16 :=
      (tendsto_order.mp hδlim).2 _ (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hs
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hmδ := hN m hm
    have hnδ := hN n hn
    have hb := hnorm m n
    nlinarith [norm_nonneg (u m - u n)]
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hc
  have heq (m : ℕ) : ‖u m - F‖ₑ = eLpNorm (fun z => G m z - F z) 2 (ν : Measure Z) := by
    rw [Lp.enorm_def]
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (u m) F, (hmem m).coeFn_toLp] with z hz hzm
    exact hz.trans (by change u m z - F z = G m z - F z; rw [hzm])
  refine ⟨F, ?_⟩
  simpa only [heq, sub_self, enorm_zero] using (hF.sub_const F).enorm


/-- Vanishing mean-square approximation by uniformly controlled ambient
Lipschitz functions produces a canonical L2 limit under weak measure convergence. -/
theorem exists_varying_L2_limit_of_lipschitz_approximants
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, ProbabilityMeasure (X i))
    {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, X i → Z) (he : ∀ i, AEMeasurable (e i) (μ i : Measure (X i)))
    {ν : ProbabilityMeasure Z} (hμ : Tendsto (fun i => (μ i).map (e i)) atTop (𝓝 ν))
    (f : ∀ i, X i → ℝ) (hf : ∀ i, AEMeasurable (f i) (μ i : Measure (X i)))
    (A : ℕ → ℕ → Z → ℝ) {K : ℕ → ℝ≥0} {B : ℝ}
    (hLip : ∀ i m, LipschitzWith (K m) (A i m)) (hB : ∀ i m z, |A i m z| ≤ B)
    {δ : ℕ → ℝ} (hδ : ∀ m, 0 ≤ δ m) (hδlim : Tendsto δ atTop (𝓝 0))
    (herr : ∀ i m, (∫⁻ x, ‖f i x - A i m (e i x)‖ₑ ^ 2 ∂(μ i : Measure (X i))) ≤
      ENNReal.ofReal (δ m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (G : ℕ → Z → ℝ) (F : Lp ℝ 2 (ν : Measure Z)),
      (∀ m, LipschitzWith (K m) (G m)) ∧ (∀ m z, |G m z| ≤ B) ∧
      Tendsto (fun m => eLpNorm (fun z => G m z - F z) 2 (ν : Measure Z)) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
        (∫⁻ x, ‖f (φ i) x - G m (e (φ i) x)‖ₑ ^ 2 ∂(μ (φ i) : Measure (X (φ i)))) ≤
          ENNReal.ofReal ε := by
  obtain ⟨φ, hφ, G, hG, hGB, ht⟩ :=
    exists_tendstoUniformly_subseq_of_countable_lipschitzWith hLip hB
  have hpair := integral_sq_sub_limits_le_of_mean_square_approximants
    (fun i => μ (φ i)) (fun i => e (φ i)) (fun i => he (φ i))
    (hμ.comp hφ.tendsto_atTop) (fun i => f (φ i)) (fun i => hf (φ i))
    (fun i => A (φ i)) G (fun m => (hG m).continuous) ht hδ (fun i => herr (φ i))
  obtain ⟨F, hF⟩ := exists_Lp_limit_of_integral_sq_sub_le ν G (fun m => (hG m).continuous)
    hGB hδ hδlim hpair
  refine ⟨φ, hφ, G, F, hG, hGB, hF, ?_⟩
  intro ε hε
  have hsmall : ∀ᶠ m in atTop, δ m < ε / 4 :=
    (tendsto_order.mp hδlim).2 _ (by positivity)
  filter_upwards [hsmall] with m hm
  let η := Real.sqrt (ε / 4)
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hηsq : η ^ 2 = ε / 4 := Real.sq_sqrt (by positivity)
  filter_upwards [Metric.tendstoUniformly_iff.mp (ht m) η hη] with i hi
  have hpert := lintegral_enorm_sub_sq_le_of_uniform_difference (μ (φ i) : Measure (X (φ i)))
    (f (φ i)) (fun x => A (φ i) m (e (φ i) x)) (fun x => G m (e (φ i) x)) hη.le
    (fun x => by simpa only [Real.dist_eq, abs_sub_comm] using (hi (e (φ i) x)).le)
  apply hpert.trans
  have hm0 := hδ m
  calc
    _ ≤ 2 * ENNReal.ofReal (δ m) + 2 * ENNReal.ofReal (η ^ 2) :=
      add_le_add (mul_le_mul' le_rfl (herr (φ i) m)) le_rfl
    _ = ENNReal.ofReal (2 * δ m + 2 * η ^ 2) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by rw [hηsq]; linarith)

end MeasureTheory

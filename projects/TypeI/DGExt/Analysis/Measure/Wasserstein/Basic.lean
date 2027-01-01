module

public import DGExt.Analysis.Measure.Wasserstein.Variance
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Basic properties of the `W_1`-Wasserstein distance and the variance

This file continues `DGExt.Analysis.Measure.Wasserstein.Defs` and
`DGExt.Analysis.Measure.Wasserstein.Variance` with the metric-space facts that Bamler,
*Entropy and heat kernel bounds on a Ricci flow background*, arXiv:2008.07093v3, uses in
§2.4 and Lemma 3.2:

* the `W_1`-distance separates Borel probability measures (`W_1(μ,ν) = 0 → μ = ν`) on any
  pseudo-metric space, with no compactness hypothesis;
* the triangle inequality for `√Var` (Lemma 3.2(1));
* the two-sided comparison `d_{W_1} ≤ √Var` and
  `√Var ≤ d_{W_1} + √Var(μ₁) + √Var(μ₂)` (Lemma 3.2(2)).

The proof of separation uses the bounded `1`-Lipschitz approximations
`x ↦ n⁻¹ * max 0 (1 - n * infDist x F)` of the indicator of a closed set `F`, dominated
convergence, and `ext_of_generate_finite` on the π-system of closed sets.  No
Stone--Weierstrass theorem and no compactness of the underlying space is needed.

The proof of Lemma 3.2(1) is Minkowski's inequality in `L²` on the product
`μ₁ ⊗ μ₂ ⊗ μ₃`, applied to `d(x₁,x₃) ≤ d(x₁,x₂) + d(x₂,x₃)`.

The proof of Lemma 3.2(2) follows Bamler's coupling argument in
*Compactness theory of the space of Super Ricci flows*, arXiv:2008.09298v2, proof of
Lemma 2.3 (the same lemma), but replaces the infimum over couplings by the dual
definition of `W_1` that this project uses: the potential
`x ↦ Var(δ_x, μ₂)^{1/2}` is `1`-Lipschitz, and its integral difference is controlled by
the dual supremum after truncation.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open MeasureTheory ENNReal Filter

namespace DifferentialGeometry

section Separation

variable {X : Type*} [PseudoMetricSpace X]

/-- The bounded approximation `x ↦ max 0 (1 - n * infDist x F)` of the indicator of a
closed set `F`.  It is bounded by `1` and `n`-Lipschitz; its `n`-th multiple inverse
`n⁻¹ • f_n` is therefore a bounded `1`-Lipschitz test function. -/
private def closedSetApprox (F : Set X) (n : ℕ) (x : X) : ℝ :=
  max 0 (1 - (n : ℝ) * Metric.infDist x F)

private theorem closedSetApprox_nonneg (F : Set X) (n : ℕ) (x : X) :
    0 ≤ closedSetApprox F n x :=
  le_max_left _ _

private theorem closedSetApprox_le_one (F : Set X) (n : ℕ) (x : X) :
    closedSetApprox F n x ≤ 1 := by
  refine max_le zero_le_one ?_
  have h : 0 ≤ (n : ℝ) * Metric.infDist x F :=
    mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg
  linarith

private theorem continuous_closedSetApprox (F : Set X) (n : ℕ) :
    Continuous (closedSetApprox F n) := by
  unfold closedSetApprox
  fun_prop

private theorem closedSetApprox_lipschitz (F : Set X) (n : ℕ) :
    LipschitzWith n (closedSetApprox F n) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  change dist (closedSetApprox F n x) (closedSetApprox F n y) ≤ (n : ℝ) * dist x y
  have hd : |Metric.infDist x F - Metric.infDist y F| ≤ dist x y := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (Metric.lipschitz_infDist_pt F).dist_le_mul x y
  calc
    dist (closedSetApprox F n x) (closedSetApprox F n y) =
        |max 0 (1 - (n : ℝ) * Metric.infDist x F) -
          max 0 (1 - (n : ℝ) * Metric.infDist y F)| := by
      rw [Real.dist_eq]
      rfl
    _ = |max (1 - (n : ℝ) * Metric.infDist x F) 0 -
          max (1 - (n : ℝ) * Metric.infDist y F) 0| := by
      rw [max_comm 0, max_comm 0]
    _ ≤ |(1 - (n : ℝ) * Metric.infDist x F) -
          (1 - (n : ℝ) * Metric.infDist y F)| :=
      abs_max_sub_max_le_abs _ _ 0
    _ = (n : ℝ) * |Metric.infDist x F - Metric.infDist y F| := by
      rw [show (1 - (n : ℝ) * Metric.infDist x F) -
          (1 - (n : ℝ) * Metric.infDist y F) =
          -((n : ℝ) * (Metric.infDist x F - Metric.infDist y F)) by ring,
        abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    _ ≤ (n : ℝ) * dist x y :=
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)

/-- The `n`-th bounded `1`-Lipschitz test function attached to a closed set.  It is
`n⁻¹ • f_n`, where `f_n` is `closedSetApprox`. -/
private def closedSetTest (F : Set X) (n : ℕ) (hn : 1 ≤ n) : BoundedOneLipschitz X where
  toFun x := (n : ℝ)⁻¹ * closedSetApprox F n x
  lipschitz := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    change dist ((n : ℝ)⁻¹ * closedSetApprox F n x)
      ((n : ℝ)⁻¹ * closedSetApprox F n y) ≤ (1 : ℝ) * dist x y
    have h := (closedSetApprox_lipschitz F n).dist_le_mul x y
    rw [Real.dist_eq] at h
    calc
      dist ((n : ℝ)⁻¹ * closedSetApprox F n x)
          ((n : ℝ)⁻¹ * closedSetApprox F n y) =
          (n : ℝ)⁻¹ * |closedSetApprox F n x - closedSetApprox F n y| := by
        rw [Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = (1 : ℝ) * dist x y := by
        have hn0 : (n : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt hn)
        field_simp
  bound := by
    refine ⟨1, zero_le_one, fun x => ?_⟩
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (closedSetApprox_nonneg F n x))]
    calc
      (n : ℝ)⁻¹ * closedSetApprox F n x ≤ (n : ℝ)⁻¹ * 1 := by
        gcongr
        exact closedSetApprox_le_one F n x
      _ ≤ 1 := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        simpa using inv_le_one_of_one_le₀ hn1

private theorem tendsto_closedSetApprox (F : Set X) (hF : IsClosed F) (hFne : F.Nonempty)
    (x : X) :
    Tendsto (fun n : ℕ => closedSetApprox F n x) atTop (𝓝 (F.indicator 1 x)) := by
  by_cases hx : x ∈ F
  · have hconst : ∀ n : ℕ, closedSetApprox F n x = 1 := by
      intro n
      simp only [closedSetApprox, Metric.infDist_zero_of_mem hx, mul_zero, sub_zero]
      norm_num
    rw [F.indicator_of_mem hx]
    exact (tendsto_const_nhds (x := (1 : ℝ))).congr'
      (Eventually.of_forall fun n => (hconst n).symm)
  · have hpos : 0 < Metric.infDist x F := (hF.notMem_iff_infDist_pos hFne).mp hx
    rw [F.indicator_of_notMem hx]
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x F)
    have hev : ∀ᶠ n : ℕ in atTop, closedSetApprox F n x = 0 := by
      refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hNle : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hn_gt : 1 / Metric.infDist x F < (n : ℝ) := lt_of_lt_of_le hN hNle
      have hnd : 1 < (n : ℝ) * Metric.infDist x F := by
        rwa [div_lt_iff₀ hpos] at hn_gt
      have hneg : 1 - (n : ℝ) * Metric.infDist x F < 0 := by linarith
      simp only [closedSetApprox, max_eq_left (le_of_lt hneg)]
    exact (tendsto_const_nhds (x := (0 : ℝ))).congr'
      (hev.mono fun n hn => hn.symm)

variable [MeasurableSpace X]

/-- If `W_1(μ,ν) = 0`, then every bounded `1`-Lipschitz test function has the same
integral against `μ` and `ν`. -/
private theorem integral_eq_of_wassersteinOne_eq_zero {μ ν : ProbabilityMeasure X}
    (h : wassersteinOne μ ν = 0) (f : BoundedOneLipschitz X) :
    ∫ x, f x ∂(μ : Measure X) = ∫ x, f x ∂(ν : Measure X) := by
  have hle : ENNReal.ofReal |lipschitzIntegralDiff μ ν f| ≤ (0 : ℝ≥0∞) := by
    rw [← h, wassersteinOne_eq_iSup_abs]
    exact le_iSup (fun g : BoundedOneLipschitz X =>
      ENNReal.ofReal |lipschitzIntegralDiff μ ν g|) f
  have habs : |lipschitzIntegralDiff μ ν f| = 0 := by
    apply le_antisymm _ (abs_nonneg _)
    exact ENNReal.ofReal_eq_zero.mp (le_antisymm hle bot_le)
  have hzero : lipschitzIntegralDiff μ ν f = 0 := abs_eq_zero.mp habs
  have : (∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ν : Measure X) = 0 := by
    simpa only [lipschitzIntegralDiff] using hzero
  linarith

variable [BorelSpace X]

/-- The `W_1`-distance, in its Lipschitz dual form, vanishes only for equal probability
measures on a Borel pseudo-metric space.  No compactness or separability is needed. -/
theorem wassersteinOne_eq_zero_iff (μ ν : ProbabilityMeasure X) :
    wassersteinOne μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    have hclosed : ∀ F : Set X, IsClosed F → (μ : Measure X) F = (ν : Measure X) F := by
      intro F hF
      by_cases hFne : F.Nonempty
      · have hdiff : ∀ n : ℕ, 1 ≤ n →
            ∫ x, closedSetApprox F n x ∂(μ : Measure X) =
              ∫ x, closedSetApprox F n x ∂(ν : Measure X) := by
          intro n hn
          have htest := integral_eq_of_wassersteinOne_eq_zero h (closedSetTest F n hn)
          have hcoe : ∀ x, (closedSetTest F n hn : X → ℝ) x =
              (n : ℝ)⁻¹ * closedSetApprox F n x := fun x => rfl
          simp only [hcoe] at htest
          rw [integral_const_mul, integral_const_mul] at htest
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
          field_simp [hn0] at htest
          exact htest
        have hseq : (fun n : ℕ => ∫ x, closedSetApprox F n x ∂(μ : Measure X)) =
            fun n : ℕ => ∫ x, closedSetApprox F n x ∂(ν : Measure X) := by
          funext n
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp [closedSetApprox]
          · exact hdiff n hn
        have hμtend : Tendsto (fun n : ℕ => ∫ x, closedSetApprox F n x ∂(μ : Measure X))
            atTop (𝓝 (∫ x, F.indicator 1 x ∂(μ : Measure X))) := by
          refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
            (fun n => (continuous_closedSetApprox F n).aestronglyMeasurable)
            (integrable_const (1 : ℝ)) (fun n => ?_)
            (Eventually.of_forall (tendsto_closedSetApprox F hF hFne))
          filter_upwards with x
          rw [Real.norm_eq_abs, abs_of_nonneg (closedSetApprox_nonneg F n x)]
          exact closedSetApprox_le_one F n x
        have hνtend : Tendsto (fun n : ℕ => ∫ x, closedSetApprox F n x ∂(μ : Measure X))
            atTop (𝓝 (∫ x, F.indicator 1 x ∂(ν : Measure X))) := by
          rw [hseq]
          refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
            (fun n => (continuous_closedSetApprox F n).aestronglyMeasurable)
            (integrable_const (1 : ℝ)) (fun n => ?_)
            (Eventually.of_forall (tendsto_closedSetApprox F hF hFne))
          filter_upwards with x
          rw [Real.norm_eq_abs, abs_of_nonneg (closedSetApprox_nonneg F n x)]
          exact closedSetApprox_le_one F n x
        have hlim := tendsto_nhds_unique hμtend hνtend
        rw [integral_indicator_one hF.measurableSet, integral_indicator_one hF.measurableSet,
          Measure.real_def, Measure.real_def] at hlim
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hlim
      · rw [Set.not_nonempty_iff_eq_empty] at hFne
        subst hFne
        simp
    apply ProbabilityMeasure.toMeasure_injective
    refine MeasureTheory.ext_of_generate_finite {s : Set X | IsClosed s} ?_ isPiSystem_isClosed
      hclosed ?_
    · exact BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed
    · simp
  · rintro rfl
    simp

/-- The `W_1`-distance separates Borel probability measures: this is the positive
definiteness part of Bamler's remark that `d_{W_1}` is a metric
(arXiv:2008.07093v3, §2.4).  The compactness hypothesis in the definition of
`WassersteinOneSeparatesMeasuresStatement` is not used: the general form is
`wassersteinOne_eq_zero_iff`. -/
theorem wassersteinOneSeparatesMeasures [CompactSpace X] :
    WassersteinOneSeparatesMeasuresStatement X :=
  fun μ ν h => (wassersteinOne_eq_zero_iff μ ν).mp h

end Separation

/-- The pointwise square of the distance, written as a real power, is `distSqKernel`. -/
private theorem ofReal_dist_rpow_two {Y : Type*} [PseudoMetricSpace Y] (x y : Y) :
    (ENNReal.ofReal (dist x y)) ^ (2 : ℝ) = distSqKernel x y := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow dist_nonneg 2]
  rfl

/-- The square of the `L²`-norm of the distance on the triple product is the variance.  A
technical Fubini computation: `x₂` integrates out because `μ₂` is a probability measure. -/
private theorem lintegral_triple_fst_snd {Y : Type*} [MeasurableSpace Y]
    (μ₁ μ₂ μ₃ : ProbabilityMeasure Y)
    (k : Y → Y → ℝ≥0∞) (hk : Measurable (Function.uncurry k)) :
    ∫⁻ z : Y × (Y × Y), k z.1 z.2.2
        ∂((μ₁ : Measure Y).prod ((μ₂ : Measure Y).prod (μ₃ : Measure Y))) =
      ∫⁻ x, ∫⁻ y, k x y ∂(μ₃ : Measure Y) ∂(μ₁ : Measure Y) := by
  have hm : AEMeasurable (fun z : Y × (Y × Y) => k z.1 z.2.2)
      ((μ₁ : Measure Y).prod ((μ₂ : Measure Y).prod (μ₃ : Measure Y))) :=
    (hk.comp (measurable_fst.prodMk measurable_snd.snd)).aemeasurable
  rw [MeasureTheory.lintegral_prod _ hm]
  congr 1 with x
  have hm' : AEMeasurable (fun y : Y × Y => k x y.2)
      ((μ₂ : Measure Y).prod (μ₃ : Measure Y)) :=
    (hk.comp (measurable_const.prodMk measurable_snd)).aemeasurable
  rw [MeasureTheory.lintegral_prod _ hm']
  simp_rw [MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ,
    mul_one]

/-- Fubini computation for the pair `(x₁,x₂)` on the triple product. -/
private theorem lintegral_triple_fst_fst {Y : Type*} [MeasurableSpace Y]
    (μ₁ μ₂ μ₃ : ProbabilityMeasure Y)
    (k : Y → Y → ℝ≥0∞) (hk : Measurable (Function.uncurry k)) :
    ∫⁻ z : Y × (Y × Y), k z.1 z.2.1
        ∂((μ₁ : Measure Y).prod ((μ₂ : Measure Y).prod (μ₃ : Measure Y))) =
      ∫⁻ x, ∫⁻ y, k x y ∂(μ₂ : Measure Y) ∂(μ₁ : Measure Y) := by
  have hm : AEMeasurable (fun z : Y × (Y × Y) => k z.1 z.2.1)
      ((μ₁ : Measure Y).prod ((μ₂ : Measure Y).prod (μ₃ : Measure Y))) :=
    (hk.comp (measurable_fst.prodMk measurable_snd.fst)).aemeasurable
  rw [MeasureTheory.lintegral_prod _ hm]
  congr 1 with x
  have hm' : AEMeasurable (fun y : Y × Y => k x y.1)
      ((μ₂ : Measure Y).prod (μ₃ : Measure Y)) :=
    (hk.comp (measurable_const.prodMk measurable_fst)).aemeasurable
  rw [MeasureTheory.lintegral_prod _ hm']
  simp_rw [MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ,
    mul_one]

/-- Fubini computation for the pair `(x₂,x₃)` on the triple product. -/
private theorem lintegral_triple_snd_snd {Y : Type*} [MeasurableSpace Y]
    (μ₁ μ₂ μ₃ : ProbabilityMeasure Y)
    (k : Y → Y → ℝ≥0∞) (hk : Measurable (Function.uncurry k)) :
    ∫⁻ z : Y × (Y × Y), k z.2.1 z.2.2
        ∂((μ₁ : Measure Y).prod ((μ₂ : Measure Y).prod (μ₃ : Measure Y))) =
      ∫⁻ x, ∫⁻ y, k x y ∂(μ₃ : Measure Y) ∂(μ₂ : Measure Y) := by
  have hm : AEMeasurable (fun z : Y × (Y × Y) => k z.2.1 z.2.2)
      ((μ₁ : Measure Y).prod ((μ₂ : Measure Y).prod (μ₃ : Measure Y))) :=
    (hk.comp (measurable_snd.fst.prodMk measurable_snd.snd)).aemeasurable
  rw [MeasureTheory.lintegral_prod _ hm]
  change ∫⁻ x : Y, ∫⁻ y : Y × Y, Function.uncurry k y
      ∂((μ₂ : Measure Y).prod (μ₃ : Measure Y)) ∂(μ₁ : Measure Y) =
    ∫⁻ x, ∫⁻ y, k x y ∂(μ₃ : Measure Y) ∂(μ₂ : Measure Y)
  have hm' : AEMeasurable (Function.uncurry k)
      ((μ₂ : Measure Y).prod (μ₃ : Measure Y)) := hk.aemeasurable
  rw [MeasureTheory.lintegral_prod _ hm']
  simp only [Function.uncurry_apply_pair]
  simp_rw [MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ,
    mul_one]

section Variance

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

variable [BorelSpace X] [SecondCountableTopology X]

/-- `d_{W_1}(μ,ν) ≤ √Var(μ,ν)`: the first inequality of Bamler's Lemma 3.2
(arXiv:2008.07093v3), obtained from the already proved squared form
`wassersteinOne_sq_le_variance` by taking square roots in `ℝ≥0∞`. -/
theorem wassersteinOne_le_sqrt_variance (μ ν : ProbabilityMeasure X) :
    wassersteinOne μ ν ≤ (variance μ ν) ^ ((1 : ℝ) / 2) := by
  have h := ENNReal.rpow_le_rpow (wassersteinOne_sq_le_variance μ ν)
    (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
  rwa [show (wassersteinOne μ ν ^ 2) ^ ((1 : ℝ) / 2) = wassersteinOne μ ν from ?_] at h
  rw [← ENNReal.rpow_natCast (wassersteinOne μ ν) 2, ← ENNReal.rpow_mul]
  norm_num

/-- Bamler's triangle inequality for the square root of the variance
(arXiv:2008.07093v3, Lemma 3.2(1), equation `(eq_Var_triangle)`):
`√Var(μ₁,μ₃) ≤ √Var(μ₁,μ₂) + √Var(μ₂,μ₃)`.  It is Minkowski's inequality in
`L²(μ₁ ⊗ μ₂ ⊗ μ₃)` applied to `d(x₁,x₃) ≤ d(x₁,x₂) + d(x₂,x₃)`. -/
theorem sqrt_variance_triangle (μ₁ μ₂ μ₃ : ProbabilityMeasure X) :
    (variance μ₁ μ₃) ^ ((1 : ℝ) / 2) ≤
      (variance μ₁ μ₂) ^ ((1 : ℝ) / 2) + (variance μ₂ μ₃) ^ ((1 : ℝ) / 2) := by
  let ρ : Measure (X × (X × X)) :=
    (μ₁ : Measure X).prod ((μ₂ : Measure X).prod (μ₃ : Measure X))
  let f : X × (X × X) → ℝ≥0∞ := fun z => ENNReal.ofReal (dist z.1 z.2.1)
  let g : X × (X × X) → ℝ≥0∞ := fun z => ENNReal.ofReal (dist z.2.1 z.2.2)
  have hf : AEMeasurable f ρ := by
    dsimp only [f, ρ]
    fun_prop
  have hg : AEMeasurable g ρ := by
    dsimp only [g, ρ]
    fun_prop
  have hmono : ∫⁻ z, (ENNReal.ofReal (dist z.1 z.2.2)) ^ (2 : ℝ) ∂ρ ≤
      ∫⁻ z, (f + g) z ^ (2 : ℝ) ∂ρ := by
    refine lintegral_mono fun z => ?_
    apply ENNReal.rpow_le_rpow _ (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [f, g]
    simp only [Pi.add_apply]
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (dist_triangle z.1 z.2.1 z.2.2)
  have hmink := ENNReal.lintegral_Lp_add_le (μ := ρ) (p := 2) hf hg
    (by norm_num : (1 : ℝ) ≤ 2)
  have h13 : ∫⁻ z, (ENNReal.ofReal (dist z.1 z.2.2)) ^ (2 : ℝ) ∂ρ = variance μ₁ μ₃ := by
    have h := lintegral_triple_fst_snd μ₁ μ₂ μ₃ distSqKernel measurable_distSqKernel
    simpa only [ρ, ofReal_dist_rpow_two, variance] using h
  have h12 : ∫⁻ z, f z ^ (2 : ℝ) ∂ρ = variance μ₁ μ₂ := by
    have h := lintegral_triple_fst_fst μ₁ μ₂ μ₃ distSqKernel measurable_distSqKernel
    simpa only [ρ, f, ofReal_dist_rpow_two, variance] using h
  have h23 : ∫⁻ z, g z ^ (2 : ℝ) ∂ρ = variance μ₂ μ₃ := by
    have h := lintegral_triple_snd_snd μ₁ μ₂ μ₃ distSqKernel measurable_distSqKernel
    simpa only [ρ, g, ofReal_dist_rpow_two, variance] using h
  calc
    (variance μ₁ μ₃) ^ ((1 : ℝ) / 2)
        = (∫⁻ z, (ENNReal.ofReal (dist z.1 z.2.2)) ^ (2 : ℝ) ∂ρ) ^ ((1 : ℝ) / 2) := by
      rw [h13]
    _ ≤ (∫⁻ z, (f + g) z ^ (2 : ℝ) ∂ρ) ^ ((1 : ℝ) / 2) :=
      ENNReal.rpow_le_rpow hmono (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
    _ ≤ (∫⁻ z, f z ^ (2 : ℝ) ∂ρ) ^ ((1 : ℝ) / 2) +
        (∫⁻ z, g z ^ (2 : ℝ) ∂ρ) ^ ((1 : ℝ) / 2) := hmink
    _ = (variance μ₁ μ₂) ^ ((1 : ℝ) / 2) + (variance μ₂ μ₃) ^ ((1 : ℝ) / 2) := by
      rw [h12, h23]


/-- The `1`-Lipschitz potential `x ↦ Var(δ_x, ν)^{1/2}` used in the proof of Bamler's
Lemma 3.2(2).  It is the `L²(ν)`-norm of `y ↦ d(x,y)`. -/
private noncomputable def variancePotential (ν : ProbabilityMeasure X) (x : X) : ℝ≥0∞ :=
  (∫⁻ y, distSqKernel x y ∂(ν : Measure X)) ^ ((1 : ℝ) / 2)

private theorem variancePotential_rpow_two (ν : ProbabilityMeasure X) (x : X) :
    (variancePotential ν x) ^ (2 : ℝ) = variance (diracProba x) ν := by
  rw [variancePotential, ← ENNReal.rpow_mul, variance_dirac_left,
    show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one]

private theorem measurable_variancePotential (ν : ProbabilityMeasure X) :
    Measurable (variancePotential ν) := by
  unfold variancePotential
  exact ENNReal.continuous_rpow_const.measurable.comp
    (Measurable.lintegral_prod_right measurable_distSqKernel)

/-- Taking the square root of a square in `ℝ≥0∞`. -/
private theorem rpow_two_rpow_half (a : ℝ≥0∞) : (a ^ 2) ^ ((1 : ℝ) / 2) = a := by
  rw [← ENNReal.rpow_natCast a 2, ← ENNReal.rpow_mul]
  norm_num

/-- Taking the square root of a real-power square in `ℝ≥0∞`. -/
private theorem rpow_two_rpow_half' (a : ℝ≥0∞) :
    (a ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = a := by
  rw [← ENNReal.rpow_mul]
  norm_num

private theorem variancePotential_le_add_dist (ν : ProbabilityMeasure X) (x y : X) :
    variancePotential ν x ≤ variancePotential ν y + ENNReal.ofReal (dist x y) := by
  unfold variancePotential
  have hle : (∫⁻ z, distSqKernel x z ∂(ν : Measure X)) ≤
      ∫⁻ z, (ENNReal.ofReal (dist y z) + ENNReal.ofReal (dist x y)) ^ (2 : ℝ)
        ∂(ν : Measure X) := by
    refine lintegral_mono fun z => ?_
    rw [← ofReal_dist_rpow_two]
    apply ENNReal.rpow_le_rpow _ (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (by simpa only [add_comm] using dist_triangle x y z)
  have hf : AEMeasurable (fun z => ENNReal.ofReal (dist y z)) (ν : Measure X) := by
    fun_prop
  have hg : AEMeasurable (fun _ : X => ENNReal.ofReal (dist x y)) (ν : Measure X) :=
    aemeasurable_const
  calc
    (∫⁻ z, distSqKernel x z ∂(ν : Measure X)) ^ ((1 : ℝ) / 2)
        ≤ (∫⁻ z, (ENNReal.ofReal (dist y z) + ENNReal.ofReal (dist x y)) ^ (2 : ℝ)
            ∂(ν : Measure X)) ^ ((1 : ℝ) / 2) :=
      ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
    _ ≤ (∫⁻ z, (ENNReal.ofReal (dist y z)) ^ (2 : ℝ) ∂(ν : Measure X)) ^
          ((1 : ℝ) / 2) +
        (∫⁻ z, (ENNReal.ofReal (dist x y)) ^ (2 : ℝ) ∂(ν : Measure X)) ^
          ((1 : ℝ) / 2) :=
      ENNReal.lintegral_Lp_add_le hf hg (by norm_num : (1 : ℝ) ≤ 2)
    _ = (∫⁻ z, distSqKernel y z ∂(ν : Measure X)) ^ ((1 : ℝ) / 2) +
        ENNReal.ofReal (dist x y) := by
      congr 1
      · simp_rw [ofReal_dist_rpow_two]
      · rw [lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ, mul_one,
          rpow_two_rpow_half']

/-- Truncation of the variance potential at height `R`, as a bounded real-valued function. -/
private noncomputable def truncatedVariancePotential (ν : ProbabilityMeasure X) (R : ℕ) (x : X) :
    ℝ :=
  (min (variancePotential ν x) (R : ℝ≥0∞)).toReal

omit [BorelSpace X] [SecondCountableTopology X] in
private theorem truncatedVariancePotential_nonneg (ν : ProbabilityMeasure X) (R : ℕ) (x : X) :
    0 ≤ truncatedVariancePotential ν R x :=
  ENNReal.toReal_nonneg

omit [BorelSpace X] [SecondCountableTopology X] in
private theorem truncatedVariancePotential_le (ν : ProbabilityMeasure X) (R : ℕ) (x : X) :
    truncatedVariancePotential ν R x ≤ (R : ℝ) := by
  unfold truncatedVariancePotential
  have h := ENNReal.toReal_mono (a := min (variancePotential ν x) (R : ℝ≥0∞))
    (b := (R : ℝ≥0∞)) (by simp) (min_le_right _ _)
  simpa only [ENNReal.toReal_natCast] using h

private theorem measurable_truncatedVariancePotential (ν : ProbabilityMeasure X) (R : ℕ) :
    Measurable (truncatedVariancePotential ν R) := by
  unfold truncatedVariancePotential
  exact ENNReal.measurable_toReal.comp
    ((measurable_variancePotential ν).min measurable_const)

/-- A real inequality for truncated `ℝ≥0∞`-valued quantities: if `a ≤ b + D` then the
truncations at a finite height `R` satisfy the same inequality after `toReal`. -/
private theorem toReal_min_le_add {a b R : ℝ≥0∞} {D : ℝ} (hR : R ≠ ⊤) (hD : 0 ≤ D)
    (h : a ≤ b + ENNReal.ofReal D) :
    (min a R).toReal ≤ (min b R).toReal + D := by
  have hmin : min a R ≤ min b R + ENNReal.ofReal D := by
    by_cases hb : b = ⊤
    · rw [hb]
      simpa only [min_top_left] using (min_le_right a R).trans le_self_add
    · by_cases hle : b ≤ R
      · rw [min_eq_left hle]
        exact (min_le_left a R).trans h
      · rw [min_eq_right (le_of_lt (lt_of_not_ge hle))]
        exact (min_le_right a R).trans le_self_add
  have hbR : min b R ≠ ⊤ := ne_top_of_le_ne_top hR (min_le_right _ _)
  have hRtop : min b R + ENNReal.ofReal D ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hbR, ENNReal.ofReal_ne_top⟩
  calc
    (min a R).toReal ≤ (min b R + ENNReal.ofReal D).toReal :=
      ENNReal.toReal_mono hRtop hmin
    _ = (min b R).toReal + D := by
      rw [ENNReal.toReal_add hbR ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hD]

private theorem truncatedVariancePotential_lipschitz (ν : ProbabilityMeasure X) (R : ℕ) :
    LipschitzWith 1 (truncatedVariancePotential ν R) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  change dist (truncatedVariancePotential ν R x) (truncatedVariancePotential ν R y) ≤
    (1 : ℝ) * dist x y
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · have h := toReal_min_le_add (R := (R : ℝ≥0∞)) (by simp) dist_nonneg
      (variancePotential_le_add_dist ν x y)
    unfold truncatedVariancePotential at ⊢
    linarith
  · have h := toReal_min_le_add (R := (R : ℝ≥0∞)) (by simp) dist_nonneg
      (variancePotential_le_add_dist ν y x)
    rw [dist_comm] at h
    unfold truncatedVariancePotential at ⊢
    linarith

private theorem integrable_truncatedVariancePotential (ν : ProbabilityMeasure X) (R : ℕ)
    (μ : ProbabilityMeasure X) :
    Integrable (truncatedVariancePotential ν R) (μ : Measure X) := by
  refine Integrable.of_bound (measurable_truncatedVariancePotential ν R).aestronglyMeasurable
    (R : ℝ) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (truncatedVariancePotential_nonneg ν R x)]
  exact truncatedVariancePotential_le ν R x

/-- The integral of the truncated variance potential is the supremum of its lower
truncations, by monotone convergence. -/
private theorem lintegral_variancePotential_eq_iSup_truncated (ν μ : ProbabilityMeasure X) :
    ∫⁻ x, variancePotential ν x ∂(μ : Measure X) =
      ⨆ R : ℕ, ENNReal.ofReal
        (∫ x, truncatedVariancePotential ν R x ∂(μ : Measure X)) := by
  have hmeas : ∀ R : ℕ, Measurable
      (fun x => min (variancePotential ν x) (R : ℝ≥0∞)) :=
    fun R => (measurable_variancePotential ν).min measurable_const
  have hmono : Monotone (fun R : ℕ => fun x =>
      min (variancePotential ν x) (R : ℝ≥0∞)) := by
    intro R S hRS x
    exact min_le_min le_rfl (by exact_mod_cast hRS)
  have htend : Tendsto (fun R : ℕ =>
      ∫⁻ x, min (variancePotential ν x) (R : ℝ≥0∞) ∂(μ : Measure X)) atTop
      (𝓝 (∫⁻ x, variancePotential ν x ∂(μ : Measure X))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun R => (hmeas R).aemeasurable) ?_ ?_
    · exact Eventually.of_forall fun x => fun R S hRS =>
        min_le_min le_rfl (by exact_mod_cast hRS)
    · refine Eventually.of_forall fun x => ?_
      have h := (tendsto_const_nhds (x := variancePotential ν x)).min
        ENNReal.tendsto_nat_nhds_top
      simpa only [min_top_right] using h
  have hmono_int : Monotone (fun R : ℕ =>
      ∫⁻ x, min (variancePotential ν x) (R : ℝ≥0∞) ∂(μ : Measure X)) := by
    intro R S hRS
    exact lintegral_mono fun x => min_le_min le_rfl (by exact_mod_cast hRS)
  have hsup := tendsto_nhds_unique htend (tendsto_atTop_iSup hmono_int)
  rw [hsup]
  refine iSup_congr fun R => ?_
  have hmin : ∀ x, min (variancePotential ν x) (R : ℝ≥0∞) =
      ENNReal.ofReal (truncatedVariancePotential ν R x) := by
    intro x
    unfold truncatedVariancePotential
    exact (ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top (by simp) (min_le_right (variancePotential ν x) _))).symm
  simp_rw [hmin]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (integrable_truncatedVariancePotential ν R μ)
    (Eventually.of_forall fun x => truncatedVariancePotential_nonneg ν R x)]

-- A bounded `1`-Lipschitz function gives a lower bound for the dual `W_1`-supremum.
omit [BorelSpace X] [SecondCountableTopology X] in
private theorem wassersteinOne_ge_of_lipschitz {f : X → ℝ} (hf : LipschitzWith 1 f)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C) (μ ν : ProbabilityMeasure X) :
    ENNReal.ofReal |(∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ν : Measure X)| ≤
      wassersteinOne μ ν := by
  let F : BoundedOneLipschitz X := ⟨f, hf, hb⟩
  rw [wassersteinOne_eq_iSup_abs]
  refine le_iSup (fun g : BoundedOneLipschitz X =>
    ENNReal.ofReal |lipschitzIntegralDiff μ ν g|) F

/-- The dual inequality at the heart of Lemma 3.2(2):
`∫ Var(δ_x,ν)^{1/2} dμ(x) ≤ W_1(μ,ν) + ∫ Var(δ_x,ν)^{1/2} dν(x)`.
The potential `x ↦ Var(δ_x,ν)^{1/2}` is `1`-Lipschitz; truncating it and using the
Lipschitz dual definition of `W_1`, then passing to the monotone limit, gives the claim. -/
private theorem lintegral_variancePotential_le (μ ν : ProbabilityMeasure X) :
    ∫⁻ x, variancePotential ν x ∂(μ : Measure X) ≤
      wassersteinOne μ ν + ∫⁻ x, variancePotential ν x ∂(ν : Measure X) := by
  have hW : ∀ R : ℕ,
      ENNReal.ofReal (∫ x, truncatedVariancePotential ν R x ∂(μ : Measure X)) ≤
        wassersteinOne μ ν +
          ENNReal.ofReal (∫ x, truncatedVariancePotential ν R x ∂(ν : Measure X)) := by
    intro R
    have hle : ENNReal.ofReal |(∫ x, truncatedVariancePotential ν R x ∂(μ : Measure X)) -
        ∫ x, truncatedVariancePotential ν R x ∂(ν : Measure X)| ≤ wassersteinOne μ ν :=
      wassersteinOne_ge_of_lipschitz (truncatedVariancePotential_lipschitz ν R)
        ⟨(R : ℝ), Nat.cast_nonneg R, fun x => by
          rw [abs_of_nonneg (truncatedVariancePotential_nonneg ν R x)]
          exact truncatedVariancePotential_le ν R x⟩ μ ν
    have hdiff : ENNReal.ofReal ((∫ x, truncatedVariancePotential ν R x ∂(μ : Measure X)) -
        ∫ x, truncatedVariancePotential ν R x ∂(ν : Measure X)) ≤ wassersteinOne μ ν :=
      (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans hle
    have hν_nonneg : 0 ≤ ∫ x, truncatedVariancePotential ν R x ∂(ν : Measure X) :=
      integral_nonneg fun x => truncatedVariancePotential_nonneg ν R x
    by_cases hnonneg : 0 ≤ (∫ x, truncatedVariancePotential ν R x ∂(μ : Measure X)) -
        ∫ x, truncatedVariancePotential ν R x ∂(ν : Measure X)
    · rw [show (∫ x, truncatedVariancePotential ν R x ∂(μ : Measure X)) =
          ((∫ x, truncatedVariancePotential ν R x ∂(μ : Measure X)) -
            ∫ x, truncatedVariancePotential ν R x ∂(ν : Measure X)) +
            ∫ x, truncatedVariancePotential ν R x ∂(ν : Measure X) by ring,
        ENNReal.ofReal_add hnonneg hν_nonneg]
      exact add_le_add_left hdiff _
    · have hle' : (∫ x, truncatedVariancePotential ν R x ∂(μ : Measure X)) ≤
          ∫ x, truncatedVariancePotential ν R x ∂(ν : Measure X) := by linarith
      exact (ENNReal.ofReal_le_ofReal hle').trans
        (le_add_left (le_refl (ENNReal.ofReal
          (∫ x, truncatedVariancePotential ν R x ∂(ν : Measure X)))))
  calc
    ∫⁻ x, variancePotential ν x ∂(μ : Measure X) =
        ⨆ R : ℕ, ENNReal.ofReal
          (∫ x, truncatedVariancePotential ν R x ∂(μ : Measure X)) :=
      lintegral_variancePotential_eq_iSup_truncated ν μ
    _ ≤ ⨆ R : ℕ, (wassersteinOne μ ν + ENNReal.ofReal
          (∫ x, truncatedVariancePotential ν R x ∂(ν : Measure X))) :=
      iSup_le fun R => (hW R).trans
        (le_iSup (fun R : ℕ => wassersteinOne μ ν + ENNReal.ofReal
          (∫ x, truncatedVariancePotential ν R x ∂(ν : Measure X))) R)
    _ = wassersteinOne μ ν + ⨆ R : ℕ, ENNReal.ofReal
          (∫ x, truncatedVariancePotential ν R x ∂(ν : Measure X)) := by
      rw [show (⨆ R : ℕ, wassersteinOne μ ν + ENNReal.ofReal
            (∫ x, truncatedVariancePotential ν R x ∂(ν : Measure X))) =
          (⨆ R : ℕ, ENNReal.ofReal
            (∫ x, truncatedVariancePotential ν R x ∂(ν : Measure X)) + wassersteinOne μ ν) by
        exact iSup_congr fun R => add_comm _ _,
        ← ENNReal.iSup_add, add_comm]
    _ = wassersteinOne μ ν + ∫⁻ x, variancePotential ν x ∂(ν : Measure X) := by
      rw [lintegral_variancePotential_eq_iSup_truncated ν ν]

/-- Measurability of `x ↦ Var(μ, δ_x)`. -/
private theorem measurable_variance_dirac (μ : ProbabilityMeasure X) :
    Measurable (fun x => variance μ (diracProba x)) := by
  have h : (fun x => variance μ (diracProba x)) =
      fun x => ∫⁻ y, distSqKernel x y ∂(μ : Measure X) := by
    funext x
    rw [variance_comm, variance_dirac_left]
  rw [h]
  exact Measurable.lintegral_prod_right measurable_distSqKernel

/-- Cauchy--Schwarz in the form used for the `√Var` term with a Dirac measure:
`∫ √Var(μ,δ_x) dμ(x) ≤ √Var(μ)`. -/
private theorem lintegral_sqrt_variance_dirac_le (μ : ProbabilityMeasure X) :
    ∫⁻ x, (variance μ (diracProba x)) ^ ((1 : ℝ) / 2) ∂(μ : Measure X) ≤
      (variance μ μ) ^ ((1 : ℝ) / 2) := by
  have hF : AEMeasurable (fun x => (variance μ (diracProba x)) ^ ((1 : ℝ) / 2))
      (μ : Measure X) :=
    (ENNReal.continuous_rpow_const.measurable.comp (measurable_variance_dirac μ)).aemeasurable
  have hcs := lintegral_sq_le_lintegral_sq (ρ := (μ : Measure X)) hF
  have hsq : ∀ x, ((variance μ (diracProba x)) ^ ((1 : ℝ) / 2)) ^ 2 =
      variance μ (diracProba x) := by
    intro x
    rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
  have hF2 : ∫⁻ x, ((variance μ (diracProba x)) ^ ((1 : ℝ) / 2)) ^ 2
      ∂(μ : Measure X) = variance μ μ := by
    simp_rw [hsq]
    have h : (fun x => variance μ (diracProba x)) =
        fun x => ∫⁻ y, distSqKernel x y ∂(μ : Measure X) := by
      funext x
      rw [variance_comm, variance_dirac_left]
    rw [h, variance]
  rw [hF2] at hcs
  have h := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
  rwa [rpow_two_rpow_half] at h

/-- Cauchy--Schwarz for the variance potential of a single measure:
`∫ Var(δ_x,μ)^{1/2} dμ(x) ≤ √Var(μ)`. -/
private theorem lintegral_variancePotential_self_le (μ : ProbabilityMeasure X) :
    ∫⁻ x, variancePotential μ x ∂(μ : Measure X) ≤ (variance μ μ) ^ ((1 : ℝ) / 2) := by
  have hF : AEMeasurable (variancePotential μ) (μ : Measure X) :=
    (measurable_variancePotential μ).aemeasurable
  have hcs := lintegral_sq_le_lintegral_sq (ρ := (μ : Measure X)) hF
  have hsq : ∀ x, (variancePotential μ x) ^ 2 = variance (diracProba x) μ := by
    intro x
    rw [← ENNReal.rpow_natCast (variancePotential μ x) 2]
    exact variancePotential_rpow_two μ x
  have hF2 : ∫⁻ x, (variancePotential μ x) ^ 2 ∂(μ : Measure X) = variance μ μ := by
    simp_rw [hsq, variance_dirac_left]
    rfl
  rw [hF2] at hcs
  have h := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
  rwa [rpow_two_rpow_half] at h

/-- Bamler's Lemma 3.2(2), upper bound for the square root of the variance
(arXiv:2008.07093v3, equation `(eq_Var_W1_relation)`):
`√Var(μ₁,μ₂) ≤ d_{W_1}(μ₁,μ₂) + √Var(μ₁) + √Var(μ₂)`.
The proof follows the coupling argument of
*Compactness theory of the space of Super Ricci flows*, arXiv:2008.09298v2, Lemma 2.3,
replacing the infimum over couplings by the Lipschitz dual definition of `W_1` via the
`1`-Lipschitz potential `x ↦ Var(δ_x, μ₂)^{1/2}`. -/
theorem sqrt_variance_le_wassersteinOne_add (μ₁ μ₂ : ProbabilityMeasure X) :
    (variance μ₁ μ₂) ^ ((1 : ℝ) / 2) ≤
      wassersteinOne μ₁ μ₂ + (varianceSelf μ₁) ^ ((1 : ℝ) / 2) +
        (varianceSelf μ₂) ^ ((1 : ℝ) / 2) := by
  have hpoint : ∀ x, (variance μ₁ μ₂) ^ ((1 : ℝ) / 2) ≤
      (variance μ₁ (diracProba x)) ^ ((1 : ℝ) / 2) + variancePotential μ₂ x := by
    intro x
    have h := sqrt_variance_triangle μ₁ (diracProba x) μ₂
    simpa only [variancePotential, variance_dirac_left] using h
  have hA : (variance μ₁ μ₂) ^ ((1 : ℝ) / 2) ≤
      ∫⁻ x, (variance μ₁ (diracProba x)) ^ ((1 : ℝ) / 2) ∂(μ₁ : Measure X) +
        ∫⁻ x, variancePotential μ₂ x ∂(μ₁ : Measure X) := by
    have hmeas : AEMeasurable
        (fun x => (variance μ₁ (diracProba x)) ^ ((1 : ℝ) / 2)) (μ₁ : Measure X) :=
      (ENNReal.continuous_rpow_const.measurable.comp
        (measurable_variance_dirac μ₁)).aemeasurable
    calc
      (variance μ₁ μ₂) ^ ((1 : ℝ) / 2) =
          ∫⁻ x, (variance μ₁ μ₂) ^ ((1 : ℝ) / 2) ∂(μ₁ : Measure X) := by
        rw [lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ, mul_one]
      _ ≤ ∫⁻ x, ((variance μ₁ (diracProba x)) ^ ((1 : ℝ) / 2) +
            variancePotential μ₂ x) ∂(μ₁ : Measure X) :=
        lintegral_mono hpoint
      _ = ∫⁻ x, (variance μ₁ (diracProba x)) ^ ((1 : ℝ) / 2) ∂(μ₁ : Measure X) +
            ∫⁻ x, variancePotential μ₂ x ∂(μ₁ : Measure X) :=
        lintegral_add_left' hmeas _
  calc
    (variance μ₁ μ₂) ^ ((1 : ℝ) / 2)
        ≤ ∫⁻ x, (variance μ₁ (diracProba x)) ^ ((1 : ℝ) / 2) ∂(μ₁ : Measure X) +
            ∫⁻ x, variancePotential μ₂ x ∂(μ₁ : Measure X) := hA
    _ ≤ (variance μ₁ μ₁) ^ ((1 : ℝ) / 2) +
          (wassersteinOne μ₁ μ₂ +
            ∫⁻ x, variancePotential μ₂ x ∂(μ₂ : Measure X)) :=
      add_le_add (lintegral_sqrt_variance_dirac_le μ₁) (lintegral_variancePotential_le μ₁ μ₂)
    _ ≤ (variance μ₁ μ₁) ^ ((1 : ℝ) / 2) +
          (wassersteinOne μ₁ μ₂ + (variance μ₂ μ₂) ^ ((1 : ℝ) / 2)) :=
      add_le_add le_rfl (add_le_add le_rfl (lintegral_variancePotential_self_le μ₂))
    _ = wassersteinOne μ₁ μ₂ + (varianceSelf μ₁) ^ ((1 : ℝ) / 2) +
          (varianceSelf μ₂) ^ ((1 : ℝ) / 2) := by
      rw [varianceSelf_eq, varianceSelf_eq]
      ac_rfl
end Variance

end DifferentialGeometry

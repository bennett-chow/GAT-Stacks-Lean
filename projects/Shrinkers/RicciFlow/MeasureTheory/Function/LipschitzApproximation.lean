/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Bounded Lipschitz approximation for every finite exponent

Bounded continuous approximation and inf-convolution give bounded Lipschitz
approximants in the extended Lp norm for every finite exponent. The proof includes
the quasi-norm range 0 < p < 1 and states the p = 0 convention explicitly.
For 1 ≤ p < infinity the corresponding classes are dense in Lp.
The unit-interval L1 corollary used for the Gaussian law retains its original API.
This implements journal Lemma 2.1(b) for finite Borel measures on metric spaces.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- The Lipschitz lower envelope `x ↦ inf_y (g y + L · dist x y)`. -/
def lipschitzEnvelope (g : X → ℝ) (L : ℝ) (x : X) : ℝ :=
  ⨅ y, g y + L * dist x y

variable {g : X → ℝ} {c L : ℝ}

theorem bddBelow_lipschitzEnvelope (hc : ∀ y, c ≤ g y) (hL : 0 ≤ L) (x : X) :
    BddBelow (range fun y => g y + L * dist x y) :=
  ⟨c, by
    rintro _ ⟨y, rfl⟩
    linarith [hc y, mul_nonneg hL (dist_nonneg (x := x) (y := y))]⟩

/-- The envelope lies below the function. -/
theorem lipschitzEnvelope_le (hc : ∀ y, c ≤ g y) (hL : 0 ≤ L) (x : X) :
    lipschitzEnvelope g L x ≤ g x :=
  (ciInf_le (bddBelow_lipschitzEnvelope hc hL x) x).trans_eq (by simp)

/-- A lower bound of the function is a lower bound of the envelope. -/
theorem le_lipschitzEnvelope (hc : ∀ y, c ≤ g y) (hL : 0 ≤ L) (x : X) :
    c ≤ lipschitzEnvelope g L x :=
  have : Nonempty X := ⟨x⟩
  le_ciInf fun y => by linarith [hc y, mul_nonneg hL (dist_nonneg (x := x) (y := y))]

/-- The envelope is `L`-Lipschitz. -/
theorem lipschitzWith_lipschitzEnvelope (hc : ∀ y, c ≤ g y) (L : ℝ≥0) :
    LipschitzWith L (lipschitzEnvelope g L) := by
  refine LipschitzWith.of_le_add_mul L fun x x' => ?_
  have : Nonempty X := ⟨x⟩
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun y => ?_
  have h1 := ciInf_le (bddBelow_lipschitzEnvelope hc L.coe_nonneg x) y
  have h2 := dist_triangle x x' y
  change lipschitzEnvelope g L x ≤ g y + L * dist x y at h1
  nlinarith [L.coe_nonneg]

/-- At a point of continuity the envelopes converge to the function as `L → ∞`. -/
theorem tendsto_lipschitzEnvelope (hc : ∀ y, c ≤ g y) {x : X} (hx : ContinuousAt g x) :
    Tendsto (fun n : ℕ => lipschitzEnvelope g n x) atTop (𝓝 (g x)) := by
  have : Nonempty X := ⟨x⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n =>
    (lipschitzEnvelope_le hc n.cast_nonneg x).trans_lt ha⟩
  obtain ⟨a', haa', ha'⟩ := exists_between ha
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hx.eventually (lt_mem_nhds ha'))
  obtain ⟨N, hN⟩ := exists_nat_gt ((a' - c) / δ)
  refine eventually_atTop.2 ⟨N, fun n hn => haa'.trans_le (le_ciInf fun y => ?_)⟩
  have hn' : (a' - c) / δ ≤ n := hN.le.trans (by exact_mod_cast hn)
  rcases lt_or_ge (dist y x) δ with hy | hy
  · have h1 : a' < g y := hball hy
    have : 0 ≤ (n : ℝ) * dist x y := by positivity
    linarith
  · have h1 : (a' - c) / δ * δ ≤ n * dist x y := by
      rw [dist_comm] at hy
      exact mul_le_mul hn' hy hδ.le (by positivity)
    rw [div_mul_cancel₀ _ hδ.ne'] at h1
    linarith [hc y]

end Metric

namespace MeasureTheory

/-- Bounded pointwise convergence to zero on a finite measure gives `eLpNorm` convergence for
every finite exponent. For `p = 0` this is Mathlib's convention `eLpNorm f 0 μ = 0`. -/
theorem tendsto_eLpNorm_of_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : p ≠ ∞) {F : ℕ → X → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) μ) {C : ℝ} (hC : ∀ n x, |F n x| ≤ C)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) p μ) atTop (𝓝 0) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [eLpNorm_exponent_zero (hF _)]
    exact tendsto_const_nhds
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp (hF _)]
  have hint : Tendsto (fun n => ∫⁻ x, ‖F n x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun n x => ‖F n x‖ₑ ^ p.toReal) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal C ^ p.toReal)
      (fun n => ((hF n).enorm).pow_const _)
      (fun n => ae_of_all _ fun x => ENNReal.rpow_le_rpow (by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hC n x)) hpr.le)
      (by simp [lintegral_const, ENNReal.mul_ne_top, ENNReal.rpow_ne_top_of_nonneg hpr.le,
        measure_ne_top])
      (ae_of_all _ fun x => by
        have h1 := ((hlim x).enorm).ennrpow_const p.toReal
        simpa [ENNReal.zero_rpow_of_pos hpr] using h1)
    simpa using h
  have hcont : Tendsto (fun y : ℝ≥0∞ => y ^ (1 / p.toReal)) (𝓝 0) (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0
    rwa [ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p.toReal)] at this
  exact hcont.comp hint

/-- Journal Lemma 2.1(b) for every finite exponent, with a quantitative error: a function in
`Lᵖ` of a finite Borel measure on a metric space is approximated in `eLpNorm` by bounded
Lipschitz functions. Bamler states it for probabilities on complete separable spaces; neither
completeness nor separability is needed. For `0 < p < 1` the quasi-triangle constant
`LpAddConst p` is absorbed into the tolerance, and `p = 0` is trivial. -/
theorem MemLp.exists_lipschitzWith_bounded_eLpNorm_sub_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {p : ℝ≥0∞}
    (hp : p ≠ ∞) {f : X → ℝ} (hf : MemLp f p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (K : ℝ≥0) (C : ℝ) (g : X → ℝ), LipschitzWith K g ∧ (∀ x, |g x| ≤ C) ∧
      eLpNorm (f - g) p μ ≤ ε := by
  set c := ENNReal.LpAddConst p
  have hc : c ≠ ∞ := (ENNReal.LpAddConst_lt_top p).ne
  set δ : ℝ≥0∞ := ε / (2 * c + 1)
  have hδ0 : 0 < δ := ENNReal.div_pos hε (by simp [ENNReal.mul_ne_top, hc])
  have hδ : c * (δ + δ) ≤ ε := by
    calc c * (δ + δ) = 2 * c * δ := by ring
      _ ≤ (2 * c + 1) * δ := by gcongr; exact le_self_add
      _ ≤ ε := ENNReal.mul_div_le
  obtain ⟨g₀, hg₀, -⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le hp hδ0.ne'
  set C : ℝ := ‖g₀‖
  have hgC (x : X) : |g₀ x| ≤ C := by simpa [Real.norm_eq_abs] using g₀.norm_coe_le_norm x
  have hglow (x : X) : -C ≤ g₀ x := (abs_le.mp (hgC x)).1
  let e : ℕ → X → ℝ := fun n => lipschitzEnvelope g₀ n
  have he (n : ℕ) (x : X) : |e n x| ≤ C := by
    rw [abs_le]
    exact ⟨le_lipschitzEnvelope hglow n.cast_nonneg x,
      (lipschitzEnvelope_le hglow n.cast_nonneg x).trans (abs_le.mp (hgC x)).2⟩
  have hel (n : ℕ) : LipschitzWith (n : ℝ≥0) (e n) := by
    simpa [e] using lipschitzWith_lipschitzEnvelope hglow (n : ℝ≥0)
  have hconv := tendsto_eLpNorm_of_bounded (μ := μ) hp (F := fun n x => g₀ x - e n x)
    (fun n => (g₀.continuous.sub (hel n).continuous).aestronglyMeasurable) (C := 2 * C)
    (fun n x => (abs_sub _ _).trans (by linarith [hgC x, he n x]))
    (fun x => by
      have := (tendsto_const_nhds (x := g₀ x)).sub
        (tendsto_lipschitzEnvelope (x := x) hglow g₀.continuous.continuousAt)
      simpa using this)
  obtain ⟨n, hn⟩ := (hconv.eventually (gt_mem_nhds hδ0)).exists
  refine ⟨n, C, e n, hel n, he n, ?_⟩
  have hsplit : f - e n = (fun x => f x - g₀ x) + (fun x => g₀ x - e n x) := by
    funext x
    simp
  calc eLpNorm (f - e n) p μ
      = eLpNorm ((fun x => f x - g₀ x) + (fun x => g₀ x - e n x)) p μ := by rw [hsplit]
    _ ≤ c * (eLpNorm (fun x => f x - g₀ x) p μ + eLpNorm (fun x => g₀ x - e n x) p μ) :=
        eLpNorm_add_le' p
    _ ≤ c * (δ + δ) := by
        gcongr
        exact hg₀
    _ ≤ ε := hδ

/-- A measurable function with values in `[0, 1]` is approximated in `L¹` of a finite Borel
measure by Lipschitz functions with values in `[0, 1]`: Bamler's Lemma 2.1(b) for `p = 1`,
clamped to the unit interval. -/
theorem exists_lipschitzWith_unitInterval_lintegral_lt {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] {u : X → ℝ}
    (hu : Measurable u) (hu01 : ∀ x, u x ∈ Icc (0 : ℝ) 1) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (K : ℝ≥0) (h : X → ℝ), LipschitzWith K h ∧ (∀ x, h x ∈ Icc (0 : ℝ) 1) ∧
      ∫⁻ x, ENNReal.ofReal |u x - h x| ∂ν < ε := by
  set η : ℝ≥0∞ := min ε 1
  have hη0 : 0 < η := lt_min hε one_pos
  have hηtop : η ≠ ∞ := (min_le_right ε 1).trans_lt ENNReal.one_lt_top |>.ne
  have hmem : MemLp u 1 ν := MemLp.of_bound hu.aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hu01 x).1, (hu01 x).2])
  obtain ⟨K, -, g, hg, -, hgu⟩ := hmem.exists_lipschitzWith_bounded_eLpNorm_sub_le
    ENNReal.one_ne_top (ENNReal.half_pos hη0.ne').ne'
  refine ⟨K, fun x => max 0 (min (g x) 1), (hg.min_const 1).const_max 0,
    fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, ?_⟩
  have hclip (x : X) : |u x - max 0 (min (g x) 1)| ≤ |u x - g x| := by
    have hu' : max 0 (min (u x) 1) = u x := by
      rw [min_eq_left (hu01 x).2, max_eq_right (hu01 x).1]
    calc |u x - max 0 (min (g x) 1)| = |max (min (u x) 1) 0 - max (min (g x) 1) 0| := by
          rw [max_comm (min (u x) 1), max_comm (min (g x) 1), hu']
      _ ≤ |min (u x) 1 - min (g x) 1| := abs_sup_sub_sup_le_abs _ _ _
      _ ≤ |u x - g x| := abs_inf_sub_inf_le_abs _ _ _
  have hfirst : ∫⁻ x, ENNReal.ofReal |u x - g x| ∂ν ≤ η / 2 := by
    rw [eLpNorm_one_eq_lintegral_enorm] at hgu
    · simpa [Real.enorm_eq_ofReal_abs] using hgu
    · exact (hu.sub hg.continuous.measurable).aestronglyMeasurable
  calc ∫⁻ x, ENNReal.ofReal |u x - max 0 (min (g x) 1)| ∂ν
      ≤ ∫⁻ x, ENNReal.ofReal |u x - g x| ∂ν :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hclip x)
    _ ≤ η / 2 := hfirst
    _ < η := ENNReal.half_lt_self hη0.ne' hηtop
    _ ≤ ε := min_le_left _ _

/-- Journal Lemma 2.1(b) as density in `Lp` for `1 ≤ p < ∞`: the classes of bounded Lipschitz
functions are dense in `Lp ℝ p μ` for any finite Borel measure on a metric space. -/
theorem Lp.dense_boundedLipschitz {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) :
    Dense {F : Lp ℝ p μ | ∃ (K : ℝ≥0) (C : ℝ) (g : X → ℝ), LipschitzWith K g ∧
      (∀ x, |g x| ≤ C) ∧ (F : X → ℝ) =ᵐ[μ] g} := by
  refine Metric.dense_iff.2 fun F r hr => ?_
  obtain ⟨K, C, g, hg, hgC, hFg⟩ := (Lp.memLp F).exists_lipschitzWith_bounded_eLpNorm_sub_le hp
    (ε := ENNReal.ofReal (r / 2)) (by simp [hr])
  have hgm : MemLp g p μ := MemLp.of_bound hg.continuous.aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hgC x)
  refine ⟨hgm.toLp g, ?_, K, C, g, hg, hgC, hgm.coeFn_toLp⟩
  rw [Metric.mem_ball, dist_comm, Lp.dist_def]
  have hcongr : eLpNorm (⇑F - ⇑(hgm.toLp g)) p μ = eLpNorm (⇑F - g) p μ :=
    eLpNorm_congr_ae (Filter.EventuallyEq.sub (Filter.EventuallyEq.refl _ _) hgm.coeFn_toLp)
  rw [hcongr]
  calc (eLpNorm (⇑F - g) p μ).toReal ≤ (ENNReal.ofReal (r / 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hFg
    _ = r / 2 := ENNReal.toReal_ofReal (by linarith)
    _ < r := by linarith

end MeasureTheory

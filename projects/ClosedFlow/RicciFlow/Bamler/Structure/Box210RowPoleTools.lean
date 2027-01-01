/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210RowFloor
import RicciFlow.Bamler.MetricFlow.ConjugateFlowWeakConvergence

/-! # Tools for the approximating poles of Bamler III, l.663–665

* `integral_mem_Icc_of_mem_Icc`: a probability average of `[a, b]`-valued data lies in `[a, b]`.
* `lipschitzWith_heat_of_mem_Icc`: in a metric flow, heat evolution over a positive gap
  `t - s` of measurable `[a, a + B]`-valued data is `B · Φ'(0) · (t - s)^{-1/2}`-Lipschitz
  (the Gaussian regularization law at initial parameter `0`).
* `abs_integral_sub_le_of_lipschitzWith`: the dual `W_1` bound for a bounded Lipschitz test.
* `exists_wassersteinOnePrimal_dirac_le_of_metricVariance_le`: on a space of bounded diameter, a
  probability of variance `≤ η²` is within `2η` of some Dirac mass.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
open Bamler Bamler.MetricFlow
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

universe u

/-- A probability average of `[a, b]`-valued measurable data lies in `[a, b]`. -/
theorem integral_mem_Icc_of_mem_Icc {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {f : X → ℝ} (hf : Measurable f) {a b : ℝ}
    (hb : ∀ x, f x ∈ Icc a b) : ∫ x, f x ∂ν ∈ Icc a b := by
  have hint : Integrable f ν := by
    refine Integrable.mono' (integrable_const (|a| + |b|)) hf.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 := (hb x).1
    have h2 := (hb x).2
    constructor <;> linarith [abs_nonneg a, abs_nonneg b, neg_abs_le a, le_abs_self b]
  constructor
  · calc a = ∫ _, a ∂ν := by simp
      _ ≤ _ := integral_mono (integrable_const a) hint fun x => (hb x).1
  · calc _ ≤ ∫ _, b ∂ν := integral_mono hint (integrable_const b) fun x => (hb x).2
      _ = b := by simp

/-- **Heat evolution of bounded data is Lipschitz.** In a metric flow, for `s < t` and measurable
`u` with values in `[a, a + B]`, `x ↦ ∫ u dν_{x;s}` is `B · Φ'(0) · (t - s)^{-1/2}`-Lipschitz.
From the Gaussian regularization law with initial parameter `0`. -/
theorem lipschitzWith_heat_of_mem_Icc {I : Set ℝ} (F : MetricFlow.{u} I) (s t : I) (hst : s < t)
    {a : ℝ} {B : ℝ≥0} (hB : 0 < B) (u : F.Slice s → ℝ) (hu : Measurable u)
    (hb : ∀ y, u y ∈ Icc a (a + B)) :
    LipschitzWith (B * (gaussianSlope * (NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)))⁻¹))
      (fun x => ∫ y, u y ∂F.kernel s t hst.le x) := by
  have hB' : (0 : ℝ) < B := hB
  set w : F.Slice s → ℝ := fun y => (u y - a) / B with hw_def
  have hwm : Measurable w := (hu.sub_const a).div_const _
  have hw : ∀ y, w y ∈ Icc (0 : ℝ) 1 := fun y => by
    have h1 := (hb y).1
    have h2 := (hb y).2
    refine ⟨div_nonneg (by linarith) hB'.le, (div_le_one hB').2 (by linarith)⟩
  have hlip : LipschitzWith (gaussianSlope * (NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)))⁻¹)
      (fun x => ∫ y, w y ∂F.kernel s t hst.le x) := by
    rcases F.gaussian_regularization s t hst 0 w hwm hw (fun h => absurd h (lt_irrefl 0)) with
      ⟨c, hc⟩ | ⟨f, hf, heq⟩
    · exact LipschitzWith.of_dist_le_mul fun x y => by
        simp only [hc, dist_self]
        positivity
    · have h := lipschitzWith_gaussianProfile.comp hf
      simp only [add_zero] at h
      simpa only [Function.comp_def, ← heq] using h
  have hint : ∀ x, Integrable w (F.kernel s t hst.le x) := fun x =>
    Integrable.mono' (integrable_const 1) hwm.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw y).1]
        exact (hw y).2)
  have heq : ∀ x, ∫ y, u y ∂F.kernel s t hst.le x =
      a + B * ∫ y, w y ∂F.kernel s t hst.le x := fun x => by
    have hu' : u = fun y => a + B * w y := by
      funext y
      rw [hw_def]
      field_simp
      ring
    rw [hu', integral_add (integrable_const a) ((hint x).const_mul _), integral_const_mul]
    simp
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [heq, heq, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_pos hB', NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hlip.dist_le_mul x y) hB'.le

/-- **The dual `W_1` bound for a bounded Lipschitz test.** -/
theorem abs_integral_sub_le_of_lipschitzWith {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (α β : ProbabilityMeasure Z) (f : Z → ℝ) {K : ℝ≥0}
    (hf : LipschitzWith K f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) {e : ℝ} (he : 0 ≤ e)
    (hW : wassersteinOnePrimal α β ≤ ENNReal.ofReal e) :
    |∫ z, f z ∂(α : Measure Z) - ∫ z, f z ∂(β : Measure Z)| ≤ K * e := by
  let G : BoundedContinuousFunction Z ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨f, hf.continuous⟩ (2 * C) fun x y => by
      change dist (f x) (f y) ≤ 2 * C
      rw [Real.dist_eq, abs_le]
      have h1 := abs_le.mp (hC x)
      have h2 := abs_le.mp (hC y)
      constructor <;> linarith
  have h := abs_integral_sub_le_mul_wassersteinOnePrimal α β G hf
  have h2 : ENNReal.ofReal |∫ z, f z ∂(α : Measure Z) - ∫ z, f z ∂(β : Measure Z)| ≤
      ENNReal.ofReal (K * e) := by
    refine h.trans ?_
    rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right hW _
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

/-- **A probability of small variance is near a Dirac mass.** On a space whose distances are
bounded, `Var(ρ) ≤ η²` gives `y` with `d_{W_1}(ρ, δ_y) ≤ 2η`: some `y` has
`∫ d(y, ·)² dρ ≤ Var(ρ)`, and `d ≤ η + d²/η`. -/
theorem exists_wassersteinOnePrimal_dirac_le_of_metricVariance_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (ρ : ProbabilityMeasure X)
    {D : ℝ} (hD : ∀ x y : X, dist x y ≤ D) {η : ℝ} (hη : 0 < η)
    (hV : metricVariance ρ ≤ η ^ 2) :
    ∃ y : X, wassersteinOnePrimal ρ (Measure.dirac y).toProbabilityMeasure ≤
      ENNReal.ofReal (2 * η) := by
  have hd2m : Measurable fun p : X × X => dist p.1 p.2 ^ 2 :=
    (continuous_dist.pow 2).measurable
  have hD0 : 0 ≤ D := (dist_nonneg).trans (hD (ρ.nonempty.some) (ρ.nonempty.some))
  have hbd : ∀ x y : X, ‖dist x y ^ 2‖ ≤ D ^ 2 := fun x y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ dist_nonneg (hD x y) 2
  have hgm : Measurable fun x : X => ∫ y, dist x y ^ 2 ∂(ρ : Measure X) :=
    (hd2m.stronglyMeasurable.integral_prod_right' (ν := (ρ : Measure X))).measurable
  have hg : Integrable (fun x : X => ∫ y, dist x y ^ 2 ∂(ρ : Measure X)) (ρ : Measure X) := by
    refine Integrable.mono' (integrable_const (D ^ 2)) hgm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall (hbd x))).trans ?_
    simp
  obtain ⟨y, hy⟩ := exists_le_integral hg
  refine ⟨y, ?_⟩
  rw [wassersteinOnePrimal_comm, wassersteinOnePrimal_dirac]
  have hmy : Measurable fun x : X => dist y x := (continuous_const.dist continuous_id).measurable
  have hint2 : Integrable (fun x : X => dist y x ^ 2) (ρ : Measure X) :=
    Integrable.mono' (integrable_const (D ^ 2)) (hmy.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => hbd y x)
  have hpt : ∀ x : X, edist y x ≤ ENNReal.ofReal (η + dist y x ^ 2 / η) := fun x => by
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt (dist y x) η with h | h
    · have : 0 ≤ dist y x ^ 2 / η := by positivity
      linarith
    · have h1 : dist y x ≤ dist y x ^ 2 / η := by
        rw [le_div_iff₀ hη, sq]
        exact mul_le_mul_of_nonneg_left h.le dist_nonneg
      linarith
  calc ∫⁻ x, edist y x ∂(ρ : Measure X)
      ≤ ∫⁻ x, ENNReal.ofReal (η + dist y x ^ 2 / η) ∂(ρ : Measure X) := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ x, (η + dist y x ^ 2 / η) ∂(ρ : Measure X)) :=
        (ofReal_integral_eq_lintegral_ofReal ((integrable_const η).add (hint2.div_const η))
          (Eventually.of_forall fun x => add_nonneg hη.le (div_nonneg (sq_nonneg _) hη.le))).symm
    _ ≤ ENNReal.ofReal (2 * η) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add (integrable_const η) (hint2.div_const η), integral_const,
          integral_div]
        simp only [probReal_univ, one_smul]
        have hle : ∫ x, dist y x ^ 2 ∂(ρ : Measure X) ≤ η ^ 2 := hy.trans hV
        have : (∫ x, dist y x ^ 2 ∂(ρ : Measure X)) / η ≤ η := by
          rw [div_le_iff₀ hη]
          nlinarith
        linarith

end RicciFlow.Bamler.Structure

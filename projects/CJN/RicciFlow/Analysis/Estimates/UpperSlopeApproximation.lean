/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Topology.MetricSpace.AsymptoticLipschitz
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual bounded Lipschitz majorants of the local asymptotic slope. Supremal
Lipschitz envelopes decrease pointwise to a bounded nonnegative upper
semicontinuous function. Applied to the real asymptotic slope, their squared
integrals converge on every finite observation measure. This supplies local
slope majorants without asserting varying-space energy recovery. -/

noncomputable section
open Set Filter
open scoped Topology NNReal BoundedContinuousFunction
namespace Metric
variable {X : Type*} [PseudoMetricSpace X]

/-- The upper Lipschitz envelope of a bounded function. -/
def upperLipschitzEnvelope (a : X → ℝ) (k : ℝ≥0) (x : X) : ℝ :=
  ⨆ y, a y - (k : ℝ) * dist x y

private theorem upperLipschitzEnvelope_bddAbove {a : X → ℝ} {L : ℝ}
    (ha : ∀ x, a x ≤ L) (k : ℝ≥0) (x : X) :
    BddAbove (range fun y => a y - (k : ℝ) * dist x y) :=
  ⟨L, by rintro _ ⟨y, rfl⟩; exact (sub_le_self _ (by positivity)).trans (ha y)⟩

theorem le_upperLipschitzEnvelope {a : X → ℝ} {L : ℝ}
    (ha : ∀ x, a x ≤ L) (k : ℝ≥0) (x : X) :
    a x ≤ upperLipschitzEnvelope a k x := by
  simpa only [upperLipschitzEnvelope, dist_self, mul_zero, sub_zero] using
    le_ciSup (upperLipschitzEnvelope_bddAbove ha k x) x

theorem upperLipschitzEnvelope_le {a : X → ℝ} {L : ℝ}
    (ha : ∀ x, a x ≤ L) (k : ℝ≥0) (x : X) :
    upperLipschitzEnvelope a k x ≤ L := by
  let : Nonempty X := ⟨x⟩
  exact ciSup_le fun y => (sub_le_self _ (by positivity)).trans (ha y)

theorem lipschitzWith_upperLipschitzEnvelope {a : X → ℝ} {L : ℝ}
    (ha : ∀ x, a x ≤ L) (k : ℝ≥0) :
    LipschitzWith k (upperLipschitzEnvelope a k) := by
  apply LipschitzWith.of_le_add_mul k
  intro x y
  let : Nonempty X := ⟨x⟩
  apply ciSup_le
  intro z
  have ht := mul_le_mul_of_nonneg_left (dist_triangle y x z) k.coe_nonneg
  have hz := le_ciSup (upperLipschitzEnvelope_bddAbove ha k y) z
  change a z - (k : ℝ) * dist y z ≤ upperLipschitzEnvelope a k y at hz
  rw [dist_comm y x] at ht
  linarith only [ht, hz]

theorem antitone_upperLipschitzEnvelope {a : X → ℝ} {L : ℝ}
    (ha : ∀ x, a x ≤ L) (x : X) : Antitone (fun k => upperLipschitzEnvelope a k x) := by
  let : Nonempty X := ⟨x⟩
  intro k l hkl
  apply ciSup_le
  intro y
  apply le_trans _ (le_ciSup (upperLipschitzEnvelope_bddAbove ha k x) y)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hkl) dist_nonneg) _

/-- Bounded nonnegative upper semicontinuous functions are decreasing pointwise
limits of nonnegative bounded Lipschitz majorants. -/
theorem tendsto_upperLipschitzEnvelope {a : X → ℝ} {L : ℝ≥0}
    (ha : UpperSemicontinuous a) (h0 : ∀ x, 0 ≤ a x) (hL : ∀ x, a x ≤ L) (x : X) :
    Tendsto (fun n : ℕ => upperLipschitzEnvelope a n x) atTop (𝓝 (a x)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (ha x (a x + ε / 2) (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_ge ((L : ℝ) / δ)
  refine ⟨N, fun n hn => ?_⟩
  have hnδ : (L : ℝ) ≤ (n : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (hN.trans (by exact_mod_cast hn))
  have hlow := le_upperLipschitzEnvelope hL (n : ℝ≥0) x
  have hhigh : upperLipschitzEnvelope a n x ≤ a x + ε / 2 := by
    let : Nonempty X := ⟨x⟩
    apply ciSup_le
    intro y
    by_cases hy : dist y x < δ
    · exact (sub_le_self _ (by positivity)).trans (hball hy).le
    · have hdist : δ ≤ dist x y := by simpa only [dist_comm] using le_of_not_gt hy
      have ht := hnδ.trans (mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg n))
      have ha0 := h0 x
      have hay := hL y
      simp only [NNReal.coe_natCast]
      linarith only [ht, ha0, hay, hε]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith only [hhigh, hε]

/-- The finite real asymptotic slope of a globally Lipschitz function is upper
semicontinuous. -/
theorem upperSemicontinuous_asymptoticLipschitz_toReal
    {f : X → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    UpperSemicontinuous (fun x => (asymptoticLipschitz f x).toReal) := by
  intro x b hb
  have hb0 : 0 < b := lt_of_le_of_lt ENNReal.toReal_nonneg hb
  have hfinite (y : X) : asymptoticLipschitz f y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (asymptoticLipschitz_le hf y)
  have hxb : asymptoticLipschitz f x < ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_toReal (hfinite x)]
    exact (ENNReal.ofReal_lt_ofReal_iff hb0).mpr hb
  filter_upwards [upperSemicontinuous_asymptoticLipschitz f x _ hxb] with y hy
  have h := (ENNReal.toReal_lt_toReal (hfinite y) ENNReal.ofReal_ne_top).mpr hy
  simpa only [ENNReal.toReal_ofReal hb0.le] using h

/-- A bounded nonnegative upper semicontinuous function admits actual bounded
continuous Lipschitz majorants with decreasing pointwise values. -/
theorem exists_bounded_lipschitz_upper_approximation {a : X → ℝ} {L : ℝ≥0}
    (ha : UpperSemicontinuous a) (h0 : ∀ x, 0 ≤ a x) (hL : ∀ x, a x ≤ L) :
    ∃ A : ℕ → X →ᵇ ℝ,
      (∀ n : ℕ, LipschitzWith n (A n)) ∧
      (∀ n x, a x ≤ A n x ∧ A n x ≤ L) ∧
      (∀ x, Antitone (fun n => A n x)) ∧
      ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (a x)) := by
  let A : ℕ → X →ᵇ ℝ := fun n => BoundedContinuousFunction.mkOfBound
    ⟨upperLipschitzEnvelope a n, (lipschitzWith_upperLipschitzEnvelope hL n).continuous⟩
    (L : ℝ) (by
      intro x y
      change |upperLipschitzEnvelope a n x - upperLipschitzEnvelope a n y| ≤ (L : ℝ)
      have hx0 := (h0 x).trans (le_upperLipschitzEnvelope hL (n : ℝ≥0) x)
      have hy0 := (h0 y).trans (le_upperLipschitzEnvelope hL (n : ℝ≥0) y)
      have hxL := upperLipschitzEnvelope_le hL (n : ℝ≥0) x
      have hyL := upperLipschitzEnvelope_le hL (n : ℝ≥0) y
      exact abs_le.mpr ⟨by linarith only [hx0, hyL], by linarith only [hy0, hxL]⟩)
  refine ⟨A, fun n => lipschitzWith_upperLipschitzEnvelope hL n,
    fun n x => ⟨le_upperLipschitzEnvelope hL n x, upperLipschitzEnvelope_le hL n x⟩,
    ?_, fun x => tendsto_upperLipschitzEnvelope ha h0 hL x⟩
  intro x m n hmn
  exact antitone_upperLipschitzEnvelope hL x (by exact_mod_cast hmn)

open MeasureTheory in
/-- On a finite observation measure, the squared integrals of the actual
Lipschitz slope majorants converge to the squared local asymptotic slope. -/
theorem exists_asymptoticLipschitz_majorants
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    ∃ A : ℕ → X →ᵇ ℝ,
      (∀ n : ℕ, LipschitzWith n (A n)) ∧
      (∀ n x, (asymptoticLipschitz f x).toReal ≤ A n x ∧ A n x ≤ L) ∧
      (∀ x, Antitone (fun n => A n x)) ∧
      (∀ x, Tendsto (fun n => A n x) atTop (𝓝 ((asymptoticLipschitz f x).toReal))) ∧
      Tendsto (fun n => ∫ x, (A n x) ^ 2 ∂μ) atTop
        (𝓝 (∫ x, (asymptoticLipschitz f x).toReal ^ 2 ∂μ)) := by
  have hL (x : X) : (asymptoticLipschitz f x).toReal ≤ L := by
    simpa only [ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top (asymptoticLipschitz_le hf x)
  obtain ⟨A, hA, hbounds, hmono, hlim⟩ := exists_bounded_lipschitz_upper_approximation
    (upperSemicontinuous_asymptoticLipschitz_toReal hf)
    (fun _ => ENNReal.toReal_nonneg) hL
  refine ⟨A, hA, hbounds, hmono, hlim, ?_⟩
  apply tendsto_integral_of_dominated_convergence (fun _ : X => (L : ℝ) ^ 2)
  · intro n
    exact ((A n).continuous.aestronglyMeasurable).pow 2
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h0 : 0 ≤ A n x := ENNReal.toReal_nonneg.trans (hbounds n x).1
    exact (sq_le_sq₀ h0 L.coe_nonneg).mpr (hbounds n x).2
  · exact Eventually.of_forall fun x => (hlim x).pow 2

end Metric

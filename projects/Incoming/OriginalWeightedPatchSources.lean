/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeWeightedPatch
import OriginalAnchorMeanSources

/-! # Weighted metric averages along a compact level set -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

universe uE uV uW

/-- The law precedes all geometric data. The weight is supported
strictly inside the chart. Only distances between an active point
and a nearby fiber point require a coordinate comparison. -/
def nativeMetricPatchContract : Prop :=
  ∀ {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ],
    ∃ (π : Measure E) (C L : ℝ), nativeSpatialLaw.{uE, uV, uW} ρ π C L ∧
    ∀ (y : E) (s A : ℝ) (f : E → ℂ) (v : E → ℝ), 0 < s → Measurable v →
    AnalyticOnNhd ℂ f (Metric.closedBall y s) → (∃ p ∈ Metric.ball y s, f p ≠ 0) →
    let B := Metric.ball y s
    let U := Metric.ball y (2 * s)
    let S := {x | x ∈ B ∧ f x ≠ 0}
    (∃ M : ℝ, ∀ x ∈ U, 0 ≤ A - v x ∧ A - v x ≤ M) →
    (∀ x d : E, ∀ r : ℝ, 0 < r → (∀ z ∈ Metric.closedBall (0 : ℂ) r, x + z • d ∈ U) →
      0 ≤ Real.circleAverage (fun z : ℂ => v (x + z • d) - v x) 0 r) →
    ∀ {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {W : Type uW} [MeasurableSpace W] [TopologicalSpace W] [ChartedSpace V W]
      [IsManifold 𝓘(ℝ, V) ∞ W]
      [RegularSpace W] [PreconnectedSpace W] (h : SmoothRiemannianMetric 𝓘(ℝ, V) W)
      (F : E → W),
      let H := fun x d =>
        let Y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x d
        h.inner (F x) Y Y
      (∀ x ∈ S, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 F x ∧ ContDiffAt ℝ 2 v x ∧
        ∀ d : E, let Q := fderiv ℝ (fderiv ℝ v) x
                 H x d = (Q d d + Q (Complex.I • d) (Complex.I • d)) / 2) →
      let : PseudoMetricSpace W := h.toPseudoMetricSpace
      ∀ (z : Completion W) (u : E → ℝ), Measurable u →
        (∀ x ∈ S, u x = dist z (F x : Completion W)) →
        ∀ {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
          (j : W → Y) (ν : Measure W) (Z : Set Y) (w : Y → ℝ) (χ : Y → E)
          (K P : Set E) (a J δ M : ℝ),
          Measurable j → Measurable w → Measurable χ → 0 < δ → 0 ≤ J → 0 ≤ M →
          (∀ x, |u x| ≤ M) → (∀ x, w x ∈ Icc (0 : ℝ) 1) →
          MeasurableSet K → (∀ z ∈ K, dist z y + δ < s) → (∀ x, w x ≠ 0 → χ x ∈ K) →
          IsCompact P → (∀ p ∈ P, p ∈ K ∧ v p = a ∧ UpperSemicontinuousAt v p) →
          (∀ x, ∀ p ∈ Z, dist x p ≤ δ → |w x - w p| ≤ J * dist x p ∧
            (w x ≠ 0 → χ p ∈ P ∧ dist (χ x) (χ p) ≤ J * dist x p)) →
          (∀ᵐ x ∂ν, w (j x) ≠ 0 → χ (j x) ∈ S ∧ F (χ (j x)) = x) →
          (ν.withDensity (fun x => ENNReal.ofReal (w (j x)))).map (χ ∘ j) ≤
            ENNReal.ofReal J • ρ.restrict K →
          let U := fun (r : ℝ) x => ∫ b, u (χ x + r • b) ∂π
          nativePatchEstimates j ν (fun x => dist z (x : Completion W)) Z w U

open Metric

private theorem patch_weight {a b u v L M J r d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hw : |a - b| ≤ J * d) (hv : |v| ≤ M)
    (hu : a ≠ 0 → |u - v| ≤ L * M / r * (J * d))
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hJ : 0 ≤ J) (hd : 0 ≤ d)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    |a * u - b * v| ≤ (L * M * J + J * M) / r * d := by
  have h : |a * (u - v)| ≤ L * M / r * (J * d) := by
    by_cases h : a = 0
    · rw [h, zero_mul, abs_zero]
      positivity
    rw [abs_mul, abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans (hu h)
  rw [show a * u - b * v = a * (u - v) + (a - b) * v by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul (a - b)]
  have h₁ := mul_le_mul hw hv (abs_nonneg _) (mul_nonneg hJ hd)
  have h₂ : J * d * M ≤ J * d * M / r :=
    (le_div_iff₀ hr).mpr (mul_le_of_le_one_right (by positivity) hr1)
  exact (add_le_add h (h₁.trans h₂)).trans_eq (by ring)

private theorem patch_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {v : E → ℝ} {p x : E} {δ M : ℝ} (hv : Measurable v) (hx : x ∈ Metric.ball p δ)
    (hb : ∀ z ∈ Metric.ball p δ, |v z| ≤ M)
    (hc : (∀ c ∈ closedBall (0 : ℂ) 1, p + c • (x - p) ∈ Metric.ball p δ) →
      0 ≤ Real.circleAverage (fun c : ℂ => v (p + c • (x - p)) - v p) 0 1) :
    v p ≤ Real.circleAverage (fun c : ℂ => v (p + c • (x - p))) 0 1 := by
  have ha (c : ℂ) (h : c ∈ closedBall (0 : ℂ) 1) : p + c • (x - p) ∈ Metric.ball p δ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (mem_closedBall_zero_iff.mp h)).trans_lt hx
  have hi : CircleIntegrable (fun c : ℂ => v (p + c • (x - p))) 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
    have hm : Continuous (fun θ : ℝ => p + circleMap 0 1 θ • (x - p)) :=
      continuous_const.add ((continuous_circleMap _ _).smul continuous_const)
    apply Integrable.of_bound (hv.comp hm.measurable).aestronglyMeasurable M
    exact ae_of_all _ fun θ =>
      (Real.norm_eq_abs _).trans_le (hb _ (ha (circleMap 0 1 θ) (by simp)))
  have hh := hc ha
  rw [Real.circleAverage_fun_sub hi (circleIntegrable_const _ _ _),
    Real.circleAverage_const, sub_nonneg] at hh
  exact hh

private theorem patch_mean_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]
    (hw : ∀ᵐ w ∂π, ‖w‖ < 1) {v : E → ℝ} {M : ℝ} {x y : E} {t s : ℝ}
    (ht : 0 < t) (hx : dist x y + t < s) (hb : ∀ z ∈ Metric.ball y s, |v z| ≤ M) :
    (∫ b, v (x + t • b) ∂π) ≤ M := by
  have h : ∀ᵐ b ∂π, ‖v (x + t • b)‖ ≤ M := by
    filter_upwards [hw] with b h
    rw [Real.norm_eq_abs]
    apply hb
    rw [mem_ball]
    apply lt_of_le_of_lt (dist_triangle _ x _)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht, add_comm]
    exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_of_le_one_right ht.le h.le)) hx
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h)

/-- Apply the probability chosen before the chart to the
original pole and inverse. Restrict chart membership to
positive weight, and derive the entire interval of log jets. -/
theorem native_metric_patch : nativeMetricPatchContract := by
  intro E _ _ _ _ _ ρ _
  obtain ⟨π, C, L, hπ, hanchor⟩ := native_anchor_limit ρ
  refine ⟨π, C, L, hπ, ?_⟩
  intro y s A f v hs hv hf hw B U S hb hc V _ _ W _ _ _ _ _ _ h F H hF _ z u hu he
    Y _ _ j ν Z w χ K P a J δ M hj hw' hχ hδ hJ hM hm hweight hK hk hact hP hp hnear hF' hd T
  have hprob : IsProbabilityMeasure π := hπ.1.2.1
  have hL := hπ.2.2.1
  obtain ⟨_, _, _, _, htt, _, hscale⟩ :=
    hπ.2.1 y s A f v hs hv hf hw hb hc h F hF z u hu he
  obtain ⟨m, hmb⟩ := hb
  have habs (x) (hx : x ∈ U) : |v x| ≤ |A| + m := by
    obtain ⟨h₁, h₂⟩ := hmb x hx
    exact abs_le.mpr ⟨by linarith [neg_le_abs A], by linarith [le_abs_self A]⟩
  have hfit (p) (hpk : p ∈ K) : Metric.ball p δ ⊆ U := by
    intro x hx
    exact mem_ball.mpr ((dist_triangle x p y).trans_lt
      (by linarith only [hk p hpk, mem_ball.mp hx, hs]))
  have ha := hanchor P v a J δ hP hv hJ hδ (fun p h => (hp p h).2)
    ⟨|A| + m, fun p h x hx => habs x (hfit p (hp p h).1 hx)⟩
    (fun p h x hx => patch_circle hv hx (fun b h' => habs b (hfit p (hp p h).1 h'))
      (fun hd => hc p (x - p) 1 zero_lt_one fun c h' => hfit p (hp p h).1 (hd c h')))
  obtain ⟨e, hel, he'⟩ := ha
  let D := 2 * (Module.finrank ℝ E : ℝ) * ∫ x in U, |v x - A| ∂ρ
  let D' := max 1 (max (J * (D / s ^ 2)) (L * M * J + J * M))
  have hD : 0 < D' := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨D', e, hD, hel, ?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto
  filter_upwards [he', hlim.eventually (gt_mem_nhds hδ), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with r hr hrδ hr0 hr1
  change 0 < r at hr0
  change r < 1 at hr1
  have hr' : r ≤ Real.sqrt r := Real.le_sqrt_of_sq_le (by nlinarith)
  have hrd : r ≤ δ := hr'.trans (le_of_lt hrδ)
  obtain ⟨hbd, hlip⟩ := hπ.2.2.2 u M r hu hM hm hr0
  have htm : Measurable (T r) := by
    have hme : Measurable (fun a : Y × E => u (χ a.1 + r • a.2)) := by fun_prop
    exact (hme.stronglyMeasurable.integral_prod_right' (ν := π)).measurable
  obtain ⟨hi, hint⟩ := htt K r hK hr0 fun b h =>
    lt_of_le_of_lt (add_le_add le_rfl hrd) (hk b h)
  have hh : ∀ᵐ x ∂ν, w (j x) ≠ 0 → dist z (x : Completion W) = u (χ (j x)) := by
    filter_upwards [hF'] with x hx hne
    rw [he _ (hx hne).1, (hx hne).2]
  obtain ⟨hi', hint'⟩ := native_weighted_patch ν (ρ.restrict K) (χ ∘ j) (w ∘ j)
    (fun x => dist z (x : Completion W)) u (fun p => ∫ b, u (p + r • b) ∂π) J hJ
    (hχ.comp hj) (hw'.comp hj) (fun x => (hweight (j x)).1) hh hd hi
  refine ⟨hr.1, hw'.mul htm, hi', ?_, ?_⟩
  · refine hint'.trans ((mul_le_mul_of_nonneg_left hint hJ).trans ?_)
    change J * (r ^ 2 * (D / s ^ 2)) ≤ D' * r ^ 2
    rw [mul_left_comm, mul_comm (r ^ 2)]
    exact mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _)
  intro x p hpZ hxp
  obtain ⟨h₁, h₂⟩ := hnear x p hpZ (hxp.trans hrd)
  constructor
  · have ht : w x ≠ 0 → |T r x - T r p| ≤ L * M / r * (J * dist x p) :=
      fun hne => (hlip (χ x) (χ p)).trans
        (mul_le_mul_of_nonneg_left (h₂ hne).2 (by positivity))
    apply (patch_weight (hweight x) h₁ (hbd (χ p)) ht hL.le hM hJ dist_nonneg hr0 hr1.le).trans
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hr0.le) dist_nonneg
  · intro hne
    let b := fun t : ℝ => ∫ w, v (χ x + Real.exp t • w) ∂π
    let g := fun t => T (Real.exp t) x
    refine ⟨b, deriv g, deriv b, deriv (deriv b), |A| + m, ?_, ?_⟩
    · have hmean := (hr.2 (χ p) (h₂ hne).1).2 (χ x)
        ((h₂ hne).2.trans (mul_le_mul_of_nonneg_left hxp hJ))
      unfold b
      rw [Real.exp_log (Real.sqrt_pos.mpr hr0), Real.exp_log hr0]
      exact (le_abs_self _).trans hmean.2
    intro t ht
    have ht' : Real.exp t ≤ δ := ((Real.exp_le_exp.mpr ht).trans_eq
      (Real.exp_log (Real.sqrt_pos.mpr hr0))).trans (le_of_lt hrδ)
    have hx : dist (χ x) y + Real.exp t < s :=
      lt_of_le_of_lt (add_le_add le_rfl ht') (hk _ (hact x hne))
    obtain ⟨hd₁, hd₂, hd₃, hd₄⟩ := hscale (χ x) t hx
    exact ⟨hd₁, hd₂, hd₃, patch_mean_upper hπ.1.2.2.2.1 (Real.exp_pos _) hx
      (fun z hz => habs z (ball_subset_ball (by linarith : s ≤ 2 * s) hz)), hd₄⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_metric_patch))

end DifferentialGeometry.PDE.RicciFlow
end

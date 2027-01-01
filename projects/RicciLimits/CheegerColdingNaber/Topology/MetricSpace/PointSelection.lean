/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.EscapingSequence
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Point selection in a proper pseudometric space

A weighted maximum produces a point with a controlled neighborhood. Applying the
result to the square root of a continuous curvature norm gives the factor-four
point selection used in CFSZ, Lemma 3. The Riemannian specialization is not part
of this file.
-/

open Filter Set

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X]

/-- A continuous function positive at `p` admits a point in `ball p r` with at least
its value at `p`, and is bounded by twice the selected value on the stated closed
ball. Only continuity on the original closed ball is required; values elsewhere
may be arbitrary, and the function need not be globally nonnegative. -/
theorem exists_mem_ball_forall_mem_closedBall_le_two_mul
    {f : X → ℝ} (p : X) {r : ℝ} (hf : ContinuousOn f (closedBall p r))
    (hr : 0 < r) (hp : 0 < f p) :
    ∃ x ∈ ball p r, f p ≤ f x ∧
      ∀ z ∈ closedBall x (r * f p / (2 * f x)), f z ≤ 2 * f x := by
  let w : X → ℝ := fun x => (r - dist x p) * f x
  have hw : ContinuousOn w (closedBall p r) :=
    (continuous_const.sub (continuous_id.dist continuous_const)).continuousOn.mul hf
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall p r).exists_isMaxOn
    ⟨p, mem_closedBall_self hr.le⟩ hw
  have hxp : dist x p ≤ r := mem_closedBall.mp hx
  have hbase : r * f p ≤ (r - dist x p) * f x := by
    simpa [w] using hmax (mem_closedBall_self hr.le)
  have hfx : 0 < f x := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxp) h
    have := mul_pos hr hp
    linarith
  have hinside : dist x p < r := by
    have := mul_pos hr hp
    nlinarith
  have hvalue : f p ≤ f x := by
    apply (mul_le_mul_iff_right₀ hr).mp
    exact hbase.trans (mul_le_mul_of_nonneg_right (sub_le_self _ dist_nonneg) hfx.le)
  refine ⟨x, mem_ball.mpr hinside, hvalue, ?_⟩
  intro z hz
  have hradius : r * f p / (2 * f x) ≤ (r - dist x p) / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * f x)).mpr
    nlinarith [hbase]
  have hzx := mem_closedBall.mp hz
  have htri := dist_triangle z x p
  have hgap : (r - dist x p) / 2 ≤ r - dist z p := by linarith
  have hzmem : z ∈ closedBall p r := mem_closedBall.mpr (by linarith)
  have hzmax : (r - dist z p) * f z ≤ (r - dist x p) * f x := hmax hzmem
  by_cases hnonpos : f z ≤ 0
  · exact hnonpos.trans (by positivity)
  · have hnonneg : 0 ≤ f z := by linarith
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hinside)).mp
    have := mul_le_mul_of_nonneg_right hgap hnonneg
    nlinarith

/-- Applying point selection to the square root gives a factor-four bound at the
square-root scale. This is the form used for a continuous curvature norm. -/
theorem exists_mem_ball_forall_mem_closedBall_le_four_mul
    {f : X → ℝ} (p : X) {r : ℝ} (hf : ContinuousOn f (closedBall p r))
    (hr : 0 < r) (hp : 0 < f p) :
    ∃ x ∈ ball p r, f p ≤ f x ∧
      ∀ z ∈ closedBall x (r * Real.sqrt (f p) / (2 * Real.sqrt (f x))),
        f z ≤ 4 * f x := by
  obtain ⟨x, hx, hvalue, hlocal⟩ :=
    exists_mem_ball_forall_mem_closedBall_le_two_mul p hf.sqrt hr (Real.sqrt_pos.mpr hp)
  have hfx : 0 < f x := Real.sqrt_pos.mp ((Real.sqrt_pos.mpr hp).trans_le hvalue)
  have hfpx : f p ≤ f x := (Real.sqrt_le_sqrt_iff hfx.le).mp hvalue
  refine ⟨x, hx, hfpx, ?_⟩
  intro z hz
  have hbound := hlocal z hz
  by_cases hnonpos : f z ≤ 0
  · exact hnonpos.trans (by positivity)
  · have hnonneg : 0 ≤ f z := by linarith
    have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg (f z))
      (by positivity : 0 ≤ 2 * Real.sqrt (f x))).mpr hbound
    nlinarith [Real.sq_sqrt hnonneg, Real.sq_sqrt hfx.le]

/-- Point selection along divergent values can be performed on a subsequence with
separated selected centers. The original centers are retained through `φ`. -/
theorem exists_separated_point_selection_sequence {f : X → ℝ} (hf : Continuous f)
    {y : ℕ → X} (hy : ∀ n, 0 < f (y n))
    (hlim : Tendsto (fun n => f (y n)) atTop atTop) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → X), StrictMono φ ∧
      Pairwise (fun i j => R < dist (x i) (x j)) ∧
      Tendsto (fun n => f (x n)) atTop atTop ∧
      ∀ n, x n ∈ ball (y (φ n)) r ∧ f (y (φ n)) ≤ f (x n) ∧
        ∀ z ∈ closedBall (x n) (r * Real.sqrt (f (y (φ n))) / (2 * Real.sqrt (f (x n)))),
          f z ≤ 4 * f (x n) := by
  choose z hz hv hb using fun n =>
    exists_mem_ball_forall_mem_closedBall_le_four_mul (y n) hf.continuousOn hr (hy n)
  have hzlim : Tendsto (fun n => f (z n)) atTop atTop := tendsto_atTop_mono hv hlim
  have hzesc := hf.tendsto_cocompact_of_comp_tendsto_atTop hzlim
  obtain ⟨φ, hφ, hsep⟩ := exists_strictMono_pairwise_dist_gt_of_tendsto_cocompact hzesc R
  exact ⟨φ, z ∘ φ, hφ, hsep, hzlim.comp hφ.tendsto_atTop,
    fun n => ⟨hz (φ n), hv (φ n), hb (φ n)⟩⟩

end Metric

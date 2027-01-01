/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continuity of integrals over radius balls

An integrable density has a continuous ball integral at every radius whose sphere
has zero measure. The statement applies to arbitrary metric measure spaces and
Bochner-integrable vector-valued densities. It is used for the regularized energy
identity, where Euclidean volume gives zero mass to every positive-radius sphere.
-/

open Set Filter MeasureTheory
open scoped Topology
namespace MeasureTheory
variable {α F : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure α}

/-- A ball integral is continuous in radius when the boundary sphere is null. -/
theorem Integrable.continuousAt_integral_ball {f : α → F} (hf : Integrable f μ)
    (a : α) {r : ℝ} (hs : μ (Metric.sphere a r) = 0) :
    ContinuousAt (fun s : ℝ => ∫ x in Metric.ball a s, f x ∂μ) r := by
  simp_rw [← integral_indicator measurableSet_ball]
  apply continuousAt_of_dominated
    (Eventually.of_forall fun s => hf.aestronglyMeasurable.indicator measurableSet_ball)
    (Eventually.of_forall fun s => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
    hf.norm
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with x hx
  have hne : dist x a ≠ r := by simpa only [Metric.mem_sphere] using hx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply (continuousAt_const (y := f x)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hlt] with s hs
    exact Set.indicator_of_mem (show x ∈ Metric.ball a s from hs) f
  · apply (continuousAt_const (y := (0 : F))).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hgt] with s hs
    exact Set.indicator_of_notMem (show x ∉ Metric.ball a s from not_lt_of_ge hs.le) f
end MeasureTheory

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
namespace MeasureTheory

section BallIntegral

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- An integral inequality on every strictly smaller closed ball passes to the
open ball. No sign, finite-measure, boundary-null, or properness hypothesis is
needed: both functions are integrable on the open ball. -/
theorem integral_ball_le_mul_integral_ball_of_closedBall
    {μ : Measure X} {f g : X → ℝ} {c : X} {R C : ℝ}
    (hf : IntegrableOn f (ball c R) μ) (hg : IntegrableOn g (ball c R) μ)
    (hbound : ∀ r < R, (∫ x in closedBall c r, f x ∂μ) ≤
      C * ∫ x in closedBall c r, g x ∂μ) :
    (∫ x in ball c R, f x ∂μ) ≤ C * ∫ x in ball c R, g x ∂μ := by
  let r (n : ℕ) : ℝ := R - (1 / 2 : ℝ) ^ (n + 1)
  let S (n : ℕ) := closedBall c (r n)
  have hrlt (n : ℕ) : r n < R := sub_lt_self _ (pow_pos (by norm_num) _)
  have hrlim : Tendsto r atTop (𝓝 R) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2)
    simpa only [r, pow_succ, zero_mul, sub_zero] using
      (tendsto_const_nhds (x := R)).sub hpow
  have hmono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro n
    apply closedBall_subset_closedBall
    change R - (1 / 2 : ℝ) ^ (n + 1) ≤ R - (1 / 2 : ℝ) ^ ((n + 1) + 1)
    rw [pow_succ (1 / 2 : ℝ) (n + 1)]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]
  have hunion : (⋃ n : ℕ, S n) = ball c R := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact lt_of_le_of_lt hn (hrlt n)
    · intro x hx
      have he : ∀ᶠ n in atTop, dist x c < r n :=
        (tendsto_order.mp hrlim).1 _ hx
      obtain ⟨n, hn⟩ := he.exists
      exact mem_iUnion.mpr ⟨n, hn.le⟩
  have hleft := tendsto_setIntegral_of_monotone (μ := μ)
    (f := f) (s := S) (fun _ => measurableSet_closedBall) hmono (by
      rw [hunion]
      exact hf)
  have hright := tendsto_setIntegral_of_monotone (μ := μ)
    (f := g) (s := S) (fun _ => measurableSet_closedBall) hmono (by
      rw [hunion]
      exact hg)
  rw [hunion] at hleft hright
  exact le_of_tendsto_of_tendsto hleft (hright.const_mul C)
    (Eventually.of_forall fun n => hbound (r n) (hrlt n))

end BallIntegral

end MeasureTheory
end

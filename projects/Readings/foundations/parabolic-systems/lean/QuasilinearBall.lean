/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A contraction with a small first jet

In the application X consists of zero-initial paths. J takes the value and
first derivative, P takes the second derivative and K solves the frozen linear
problem. Only the norm of J has to become small. The analytic bounds for these
operators and the coefficient maps are hypotheses.
-/

noncomputable section

namespace RicciFlow.Analysis.QuasilinearBall

open Metric Set
open scoped NNReal

variable {X Y Z W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The part of the forcing containing a second derivative of the trial path. -/
def leading (J : X →L[ℝ] Z) (P : X →L[ℝ] W) (A : Z → W →L[ℝ] Y) (v : X) : Y :=
  (A (J v) - A 0) (P v)

/-- One frozen linear solve. The lower terms include the initial forcing. -/
def step (J : X →L[ℝ] Z) (P : X →L[ℝ] W) (K : Y →L[ℝ] X)
    (A : Z → W →L[ℝ] Y) (B : Z → Y) (v : X) : X :=
  K (leading J P A v + B (J v))

-- BEGIN READER leading_sub_le
theorem leading_sub_le
    (J : X →L[ℝ] Z) (P : X →L[ℝ] W) (A : Z → W →L[ℝ] Y)
    {R a : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a)
    (hA : ∀ z w, ‖z‖ ≤ ‖J‖ * R → ‖w‖ ≤ ‖J‖ * R →
      ‖A z - A w‖ ≤ a * ‖z - w‖)
    {v w : X} (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖leading J P A v - leading J P A w‖ ≤
      2 * a * R * ‖P‖ * ‖J‖ * ‖v - w‖ := by
  have hjv := (J.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg J))
  have hjw := (J.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg J))
  have hz : ‖(0 : Z)‖ ≤ ‖J‖ * R := by rw [norm_zero]; positivity
  have h1 := hA (J v) 0 hjv hz
  rw [sub_zero] at h1
  have h2 := hA (J v) (J w) hjv hjw
  rw [← map_sub] at h2
  have eq : leading J P A v - leading J P A w =
      (A (J v) - A 0) (P (v - w)) + (A (J v) - A (J w)) (P w) := by
    simp only [leading, sub_apply, map_sub]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ ‖A (J v) - A 0‖ * ‖P (v - w)‖ + ‖A (J v) - A (J w)‖ * ‖P w‖ :=
      add_le_add ((A (J v) - A 0).le_opNorm _) ((A (J v) - A (J w)).le_opNorm _)
    _ ≤ a * (‖J‖ * R) * (‖P‖ * ‖v - w‖) +
        a * (‖J‖ * ‖v - w‖) * (‖P‖ * R) := by
      have hpw := (P.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg P))
      have h3 := h1.trans (mul_le_mul_of_nonneg_left hjv ha)
      have h4 := h2.trans (mul_le_mul_of_nonneg_left (J.le_opNorm (v - w)) ha)
      have h5 := P.le_opNorm (v - w)
      gcongr
    _ = _ := by ring
-- END READER leading_sub_le

-- BEGIN READER step_sub_le
theorem step_sub_le
    (J : X →L[ℝ] Z) (P : X →L[ℝ] W) (K : Y →L[ℝ] X)
    (A : Z → W →L[ℝ] Y) (B : Z → Y)
    {R a b : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ z w, ‖z‖ ≤ ‖J‖ * R → ‖w‖ ≤ ‖J‖ * R →
      ‖A z - A w‖ ≤ a * ‖z - w‖)
    (hB : ∀ z w, ‖z‖ ≤ ‖J‖ * R → ‖w‖ ≤ ‖J‖ * R →
      ‖B z - B w‖ ≤ b * ‖z - w‖)
    {v w : X} (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖step J P K A B v - step J P K A B w‖ ≤
      ‖K‖ * (2 * a * R * ‖P‖ + b) * ‖J‖ * ‖v - w‖ := by
  have hjv := (J.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg J))
  have hjw := (J.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg J))
  have hlow := hB _ _ hjv hjw
  rw [← map_sub] at hlow
  have hlow' := hlow.trans (mul_le_mul_of_nonneg_left (J.le_opNorm (v - w)) hb)
  have hhigh := leading_sub_le J P A hR ha hA hv hw
  unfold step
  rw [← map_sub, add_sub_add_comm]
  refine (K.le_opNorm _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add hhigh hlow')) (norm_nonneg K)).trans ?_
  exact le_of_eq (by ring)
-- END READER step_sub_le

-- BEGIN READER existsUnique_step
theorem existsUnique_step [CompleteSpace X]
    (J : X →L[ℝ] Z) (P : X →L[ℝ] W) (K : Y →L[ℝ] X)
    (A : Z → W →L[ℝ] Y) (B : Z → Y)
    {R a b : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ z w, ‖z‖ ≤ ‖J‖ * R → ‖w‖ ≤ ‖J‖ * R →
      ‖A z - A w‖ ≤ a * ‖z - w‖)
    (hB : ∀ z w, ‖z‖ ≤ ‖J‖ * R → ‖w‖ ≤ ‖J‖ * R →
      ‖B z - B w‖ ≤ b * ‖z - w‖)
    (hzero : ‖K (B 0)‖ ≤ R / 2)
    (hsmall : ‖K‖ * (2 * a * R * ‖P‖ + b) * ‖J‖ ≤ 1 / 2) :
    ∃! v : X, ‖v‖ ≤ R ∧ step J P K A B v = v := by
  let F := step J P K A B
  have hL : ∀ v w : X, ‖v‖ ≤ R → ‖w‖ ≤ R → ‖F v - F w‖ ≤ 1 / 2 * ‖v - w‖ := by
    intro v w hv hw
    exact (step_sub_le J P K A B hR ha hb hA hB hv hw).trans
      (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  have hz : ‖F 0‖ ≤ R / 2 := by simpa [F, step, leading] using hzero
  have hm : MapsTo F (closedBall 0 R) (closedBall 0 R) := by
    intro v hv
    rw [mem_closedBall, dist_zero_right] at hv ⊢
    have h := hL v 0 hv (by simpa using hR)
    rw [sub_zero] at h
    have ht := norm_sub_le_norm_sub_add_norm_sub (F v) (F 0) 0
    rw [sub_zero, sub_zero] at ht
    linarith
  have hc : ContractingWith (1 / 2 : ℝ≥0) (hm.restrict F _ _) := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro v w
    change dist (F v) (F w) ≤ _ * dist (v : X) (w : X)
    rw [dist_eq_norm, dist_eq_norm]
    have hv := v.property
    have hw := w.property
    rw [mem_closedBall, dist_zero_right] at hv hw
    simpa using hL v w hv hw
  obtain ⟨v, hv, hfixed, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hc (mem_closedBall_self hR) (edist_ne_top _ _)
  rw [mem_closedBall, dist_zero_right] at hv
  have hfv : F v = v := hfixed
  refine ⟨v, ⟨hv, hfv⟩, ?_⟩
  rintro w ⟨hw, hfw⟩
  change F w = w at hfw
  have h := hL w v hw hv
  rw [hfw, hfv] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (w - v)]))
-- END READER existsUnique_step

end RicciFlow.Analysis.QuasilinearBall

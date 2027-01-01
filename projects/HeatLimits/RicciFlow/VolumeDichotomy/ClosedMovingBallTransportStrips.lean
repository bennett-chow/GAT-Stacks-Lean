import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportBounds
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Concrete dyadic old - time strips and a finite center - worldline schedule -/
noncomputable section
open Set
open scoped BigOperators
namespace RicciFlow.VolumeDichotomy

/-- The late endpoint of the k - th old - time dyadic strip. -/
def closedMovingBallStripTime (k : ℕ) : ℝ := 1 - (2 : ℝ) ^ k

/-- Its physical radius, whose square is the duration of the strip. -/
def closedMovingBallStripRadius (k : ℕ) : ℝ := (Real.sqrt 2) ^ k

theorem closedMovingBallStripRadius_pos (k : ℕ) : 0 < closedMovingBallStripRadius k :=
  pow_pos (Real.sqrt_pos.mpr (by norm_num)) _

theorem closedMovingBallStripRadius_sq (k : ℕ) :
    (closedMovingBallStripRadius k) ^ 2 = (2 : ℝ) ^ k := by
  unfold closedMovingBallStripRadius
  rw [← pow_mul, Nat.mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]

theorem closedMovingBall_strip_duration (k : ℕ) :
    closedMovingBallStripTime k - closedMovingBallStripTime (k + 1) =
      (closedMovingBallStripRadius k) ^ 2 := by
  rw [closedMovingBallStripRadius_sq]
  unfold closedMovingBallStripTime
  rw [pow_succ]
  ring

theorem closedMovingBall_strip_time_nonpos (k : ℕ) : closedMovingBallStripTime k ≤ 0 := by
  have h : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  unfold closedMovingBallStripTime
  linarith

/-- Every nonpositive target time lies in a dyadic strip. -/
theorem closedMovingBall_exists_target_strip {t : ℝ} (ht : t ≤ 0) :
    ∃ n : ℕ, (2 : ℝ) ^ n ≤ 1 - t ∧ t ∈
      Icc (closedMovingBallStripTime (n + 1)) (closedMovingBallStripTime n) := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (show 1 ≤ 1 - t by linarith)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, hn, ?_, ?_⟩ <;> unfold closedMovingBallStripTime <;> linarith

/-- All strips up to the target scale are contained in the background [-2q,0]. -/
theorem closedMovingBall_strip_subset_background {q : ℝ} {n i : ℕ}
    (hn : (2 : ℝ) ^ n ≤ q) (hi : i ≤ n) :
    Icc (closedMovingBallStripTime (i + 1)) (closedMovingBallStripTime i) ⊆ Icc (-2 * q) 0 := by
  have hm := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi
  have hpow : (2 : ℝ) ^ (i + 1) ≤ 2 * q := by
    rw [pow_succ]
    nlinarith [hm]
  intro s hs
  have hup := closedMovingBall_strip_time_nonpos i
  constructor
  · unfold closedMovingBallStripTime at hs
    linarith [hs.1]
  · exact hs.2.trans hup

/-- A P - star radius with L² ≥ 2 places its common base before every strip. -/
theorem closedMovingBall_strip_subset_common_base {q L : ℝ} {n i : ℕ}
    (hn : (2 : ℝ) ^ n ≤ q) (hi : i ≤ n) (hL : 2 ≤ L ^ 2) :
    Icc (closedMovingBallStripTime (i + 1)) (closedMovingBallStripTime i) ⊆
      Icc (-L ^ 2 * q) 0 := by
  have hq : 0 ≤ q := (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n).trans hn
  have hm := mul_le_mul_of_nonneg_right hL hq
  intro s hs
  have hb := closedMovingBall_strip_subset_background hn hi hs
  exact ⟨by nlinarith [hb.1], hb.2⟩

/-- The center chain starts at zero, follows the dyadic endpoints, and then
stays at the requested target. No probability at an invalid time is needed. -/
def closedMovingBallChainTime (n : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  if i ≤ n then closedMovingBallStripTime i else t

@[simp] theorem closedMovingBallChainTime_zero (n : ℕ) (t : ℝ) :
    closedMovingBallChainTime n t 0 = 0 := by
  simp [closedMovingBallChainTime, closedMovingBallStripTime]

@[simp] theorem closedMovingBallChainTime_last (n : ℕ) (t : ℝ) :
    closedMovingBallChainTime n t (n + 1) = t := by
  simp [closedMovingBallChainTime]

/-- Each consecutive pair of actual pole times belongs to its controlled strip. -/
theorem closedMovingBall_chain_endpoints_in_strip {n i : ℕ} {t : ℝ}
    (ht : t ∈ Icc (closedMovingBallStripTime (n + 1)) (closedMovingBallStripTime n))
    (hi : i < n + 1) :
    closedMovingBallChainTime n t i ∈
      Icc (closedMovingBallStripTime (i + 1)) (closedMovingBallStripTime i) ∧
    closedMovingBallChainTime n t (i + 1) ∈
      Icc (closedMovingBallStripTime (i + 1)) (closedMovingBallStripTime i) := by
  have hin : i ≤ n := Nat.le_of_lt_succ hi
  have hm : closedMovingBallStripTime (i + 1) ≤ closedMovingBallStripTime i := by
    have hh := closedMovingBall_strip_duration i
    have hp := sq_nonneg (closedMovingBallStripRadius i)
    linarith
  constructor
  · simp only [closedMovingBallChainTime, ite_eq_left hin]
    exact ⟨hm, le_rfl⟩
  · rcases lt_or_eq_of_le hin with hlt | rfl
    · simp only [closedMovingBallChainTime, ite_eq_left (Nat.succ_le_of_lt hlt)]
      exact ⟨le_rfl, hm⟩
    · simpa only [closedMovingBallChainTime_last] using ht

end RicciFlow.VolumeDichotomy

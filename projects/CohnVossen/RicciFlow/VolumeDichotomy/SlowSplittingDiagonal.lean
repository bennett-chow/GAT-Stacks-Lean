/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarClosedDiagonalLimit
import Mathlib.Data.Nat.Find

/-! # Choosing a slow tolerance on increasing closed time slabs -/
noncomputable section
open Filter RicciFlow.Bamler.Structure
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Any countable collection of eventual outer-row requirements can be
realized on the original sequence by letting its accuracy index grow slowly. -/
theorem exists_slow_row_accuracy (P : ℕ → ℕ → Prop)
    (hP : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ n in atTop, P (k n) n := by
  classical
  choose N hN using fun k => eventually_atTop.1 (hP k)
  let k (n : ℕ) := Nat.findGreatest (fun r => N r ≤ n) n
  refine ⟨k,tendsto_atTop.2 (fun r => ?_),?_⟩
  · filter_upwards [eventually_ge_atTop (N r),eventually_ge_atTop r] with n hn hr
    exact Nat.le_findGreatest (P := fun s => N s ≤ n) hr hn
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact hN (k n) n (Nat.findGreatest_spec (P := fun s => N s ≤ n) (Nat.zero_le _) hn)

/-- The compact set, source index, center and finite extra tests may all
depend on the outer row. First fix each desired tolerance, then take the
outer index far enough, and only then choose the inner row. The required
splitting band and true weak-to-strong threshold are enforced together. -/
theorem exists_slow_splitting_diagonal (h : ℝ) (P : ℝ → ℕ → ℕ → Prop) (A : ℕ → ℕ → Prop)
    (hP : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ n in atTop, ∀ᶠ j in atTop, P δ n j)
    (hA : ∀ n, ∀ᶠ j in atTop, A n j) :
    ∃ (ε δ : ℕ → ℝ) (j : ℕ → ℕ), Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 < ε n) ∧
      (∀ n, 0 < δ n ∧ δ n < 1 ∧ δ n ≤ weakToStrongSplittingThreshold (ε n)) ∧
      ∀ᶠ n : ℕ in atTop, -((n:ℝ)+1) ≤ splittingStart h (δ n) 1 ∧
        n ≤ j n ∧ A n (j n) ∧ P (δ n) n (j n) := by
  classical
  let e (k : ℕ) := 1/((k:ℝ)+1)
  let d (k : ℕ) := min (e k / 2) (weakToStrongSplittingThreshold (e k))
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  have hd (k : ℕ) : 0 < d k := lt_min (half_pos (he k)) (weakToStrongSplittingThreshold_pos _)
  have hd' (k : ℕ) : d k < 1 := by
    have h1 : e k ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact (min_le_left _ _).trans_lt (by linarith)
  let C (k n : ℕ) := -((n:ℝ)+1) ≤ splittingStart h (d k) 1 ∧
    ∃ j ≥ n, A n j ∧ P (d k) n j
  have hC (k : ℕ) : ∀ᶠ n in atTop, C k n := by
    obtain ⟨N,hN⟩ := exists_nat_ge (-splittingStart h (d k) 1)
    filter_upwards [eventually_ge_atTop N, hP (d k) (hd k) (hd' k)] with n hn hp
    exact ⟨by linarith [show (N:ℝ) ≤ n by exact_mod_cast hn],
      ((eventually_ge_atTop n).and ((hA n).and hp)).exists⟩
  obtain ⟨k,hk,hselect⟩ := exists_slow_row_accuracy C hC
  let j (n : ℕ) := if hv : C (k n) n then hv.2.choose else n
  refine ⟨e ∘ k,d ∘ k,j,tendsto_one_div_add_atTop_nhds_zero_nat.comp hk,
    fun n => he (k n),fun n => ⟨hd _,hd' _,min_le_right _ _⟩,?_⟩
  filter_upwards [hselect] with n hn
  exact ⟨hn.1, by simpa [j,hn] using hn.2.choose_spec⟩

end RicciFlow.VolumeDichotomy

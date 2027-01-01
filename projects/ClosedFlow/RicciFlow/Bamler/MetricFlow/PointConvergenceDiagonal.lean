/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointConvergenceWindows
import RicciFlow.Order.OrdConnectedExhaustion
/-! # Diagonals of convergent source points
A sequence in the limit flow converging in its natural topology and actual
source rows converging to its points admit a single strict source diagonal.
It converges in the same correspondence and preserves any rowwise eventual
predicate. Only the limit time interval must be order connected; empty open
pasts are included and no concentration or pair-convergence premise is added.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence MetricFlow.SmoothConvergence

private theorem strict_selection {Q : ℕ → ℕ → Prop}
    (hQ : ∀ j, ∀ᶠ k in atTop, Q j k) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ j, Q j (κ j) := by
  classical
  choose N hN using fun j => eventually_atTop.mp (hQ j)
  let κ : ℕ → ℕ := Nat.rec (N 0) (fun j k => max (N (j + 1)) (k + 1))
  have hκ (j : ℕ) : N j ≤ κ j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_left _ _
  refine ⟨κ, strictMono_nat_of_lt_succ fun j => ?_, fun j => hN j _ (hκ j)⟩
  exact (Nat.lt_succ_self (κ j)).trans_le (le_max_right _ _)

/-- Actual convergent source rows admit a strict diagonal converging to the
natural-topology limit, while preserving any rowwise eventual predicate. -/
theorem exists_pointConvergesWithin_diagonal
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hI : (P none).times.OrdConnected)
    (z : (P none).flow.SpaceTime) (zs : ℕ → (P none).flow.SpaceTime)
    (hzs : Tendsto zs atTop (𝓝 z))
    (ys : ∀ _j k : ℕ, (P (some k)).flow.SpaceTime)
    (hy : ∀ j, C.PointConvergesWithin
      (fun o => (extend (zs j) (ys j) o).time)
      (fun o => (extend (zs j) (ys j) o).point) J)
    (Q : ℕ → ℕ → Prop) (hQ : ∀ j, ∀ᶠ k in atTop, Q j k) :
    ∃ φ κ : ℕ → ℕ, StrictMono φ ∧ StrictMono κ ∧ (∀ j, Q (φ j) (κ j)) ∧
      let Y : ∀ o, (P (Option.map κ o)).flow.SpaceTime := fun o => match o with
        | none => z | some j => ys (φ j) (κ j)
      (C.reindex (Option.map κ)).PointConvergesWithin
        (fun o => (Y o).time) (fun o => (Y o).point) J := by
  classical
  obtain ⟨a, b, _, _, hsub, hcof⟩ :=
    (hI.inter ordConnected_Iio).exists_Icc_exhaustion
  let r (j : ℕ) : ℝ≥0 := 1 / ((j : ℝ≥0) + 1)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hV (j : ℕ) : ∃ V ∈ 𝓝 z, ∀ w ∈ V,
      ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend w xs o).time)
        (fun o => (extend w xs o).point) J →
      ∀ᶠ k in atTop, KernelWindowGood C J
        (fun o => (extend z xs o).time) (fun o => (extend z xs o).time.2)
        z.point (Icc (a j) (b j)) (2 * (r j : ℝ≥0∞)) k (xs k).point := by
    by_cases hab : a j ≤ b j
    · exact exists_nhds_eventually_kernelWindowGood C z (a j)
        ⟨b j, (hsub j ⟨hab, le_rfl⟩).1⟩ (hsub j ⟨hab, le_rfl⟩).2
        (fun s hs => (hsub j hs).1) (r j) (hr j)
    · refine ⟨univ, univ_mem, fun w _ xs _ => Eventually.of_forall fun k => ?_⟩
      have he : Icc (a j) (b j) = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hab)
      refine ⟨∅, nullMeasurableSet_empty, empty_subset _, by simp, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [he]
  choose V hVz hVgood using hV
  obtain ⟨φ, hφ, hφV⟩ := strict_selection (fun j => hzs.eventually (hVz j))
  have hpick (j : ℕ) : ∀ᶠ k in atTop,
      Q (φ j) k ∧
      KernelWindowGood C J
        (fun o => (extend z (ys (φ j)) o).time)
        (fun o => (extend z (ys (φ j)) o).time.2)
        z.point (Icc (a j) (b j)) (2 * (r j : ℝ≥0∞)) k (ys (φ j) k).point ∧
      |((ys (φ j) k).time : ℝ) - (zs (φ j)).time| < (r j : ℝ) := by
    have ht : Tendsto (fun k => ((ys (φ j) k).time : ℝ)) atTop
        (𝓝 ((zs (φ j)).time : ℝ)) := (hy (φ j)).1
    have hdiff : Tendsto
        (fun k => |((ys (φ j) k).time : ℝ) - (zs (φ j)).time|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using
        (ht.sub (tendsto_const_nhds (x := ((zs (φ j)).time : ℝ)))).abs
    have hh := hdiff.eventually (gt_mem_nhds (show (0 : ℝ) < r j from hr j))
    filter_upwards [hQ (φ j), hVgood j (zs (φ j)) (hφV j) (ys (φ j)) (hy (φ j)),
      hh] with k hk hg ht
    exact ⟨hk, hg, by simpa only [sub_self, abs_zero] using ht⟩
  obtain ⟨κ, hκ, hκgood⟩ := strict_selection hpick
  refine ⟨φ, κ, hφ, hκ, fun j => (hκgood j).1, ?_⟩
  intro Y
  have hrt : Tendsto (fun j => (r j : ℝ)) atTop (𝓝 0) := by
    simpa only [r, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add,
      NNReal.coe_natCast] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hdiff : Tendsto (fun j => ((ys (φ j) (κ j)).time : ℝ) - (zs (φ j)).time)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hrt
    exact Eventually.of_forall fun j => (hκgood j).2.2.le
  have hzt := ((P none).flow.continuous_time.tendsto z).comp (hzs.comp hφ.tendsto_atTop)
  have htlim : Tendsto (fun j => ((Y (some j)).time : ℝ)) atTop (𝓝 (z.time : ℝ)) := by
    have hh := hdiff.add hzt
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hh
  have hε : Tendsto (fun j => 2 * (r j : ℝ≥0∞)) atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.const_mul (a := 2)
      (ENNReal.tendsto_ofReal hrt) (Or.inr (by norm_num))
    simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_zero, mul_zero] using hh
  apply pointConvergesWithin_of_eventually_kernelWindowGood
    (C.reindex (Option.map κ)) (fun o => (Y o).time) (fun o => (Y o).time.2)
    (fun o => (Y o).point) htlim (fun j => Icc (a j) (b j)) hcof
    (fun j => 2 * (r j : ℝ≥0∞)) hε
  refine Eventually.of_forall fun j => ?_
  exact (hκgood j).2.1
end Bamler.MetricFlowPair

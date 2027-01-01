/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.PointConvergenceWindows
import RicciFlow.Order.OrdConnectedExhaustion

/-! # Selecting fixed-time representatives on frequent curvature-radius rows

The convergence-window estimates are those used in the pinned
`PointConvergenceDiagonal`. A radius limsup need only be realized on
infinitely many rows for each observed point. Those rows may be disjoint for
different points.
-/

noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Along a sequence converging in the natural spacetime topology, select
actual comparison rows at the prescribed limit time satisfying any rowwise
frequent condition. Both selections are strictly increasing. -/
theorem closed_fixed_slice_diagonal_of_frequent_rows
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A) (ord : (P none).times.OrdConnected)
    (z : (P none).flow.SpaceTime) (zs : ℕ → (P none).flow.SpaceTime)
    (lim : Tendsto zs atTop (𝓝 z)) (xs : ∀ _j k : ℕ, (P (some k)).flow.SpaceTime)
    (conv : ∀ j, C.PointConvergesWithin (fun o => (extend (zs j) (xs j) o).time)
      (fun o => (extend (zs j) (xs j) o).point) J)
    (G : ℕ → ℕ → Prop) (freq : ∀ j, ∃ᶠ k in atTop,
      ((xs j k).time : ℝ) = z.time ∧ G j k) :
    ∃ φ κ : ℕ → ℕ, StrictMono φ ∧ StrictMono κ ∧ (∀ j, G (φ j) (κ j)) ∧
      let Y := extend (P := fun o => P (o.map κ)) z (fun j => xs (φ j) (κ j))
      (C.reindex (Option.map κ)).PointConvergesWithin (fun o => (Y o).time)
        (fun o => (Y o).point) J := by
  have window : ((P none).times ∩ Iio (z.time : ℝ)).OrdConnected := ord.inter ordConnected_Iio
  obtain ⟨a, b, _, _, included, exhaustive⟩ := window.exists_Icc_exhaustion
  let r (j : ℕ) : ℝ≥0 := 1 / ((j : ℝ≥0) + 1)
  have pos (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  let good (j m k : ℕ) := KernelWindowGood C J (fun o => (extend z (xs m) o).time)
    (fun o => (extend z (xs m) o).time.2) z.point (Icc (a j) (b j))
    (2 * (r j : ℝ≥0∞)) k (xs m k).point
  have tests (j : ℕ) : ∀ᶠ m in atTop, ∀ᶠ k in atTop, good j m k := by
    by_cases nonempty : a j ≤ b j
    · obtain ⟨V, near, ok⟩ := exists_nhds_eventually_kernelWindowGood C z (a j)
        ⟨b j, (included j ⟨nonempty, le_rfl⟩).1⟩ (included j ⟨nonempty, le_rfl⟩).2
        (fun s hs => (included j hs).1) (r j) (pos j)
      exact (lim.eventually near).mono fun m hm => ok (zs m) hm (xs m) (conv m)
    · have empty : Icc (a j) (b j) = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge nonempty)
      refine .of_forall fun _ => .of_forall fun _ => ?_
      exact ⟨∅, nullMeasurableSet_empty, empty_subset _, by simp, by simp [empty],
        by simp [empty], by simp [empty], by simp [empty], by simp [empty]⟩
  obtain ⟨φ, hφ, bands⟩ := extraction_forall_of_frequently (fun j => (tests j).frequently)
  obtain ⟨κ, hκ, picked⟩ := extraction_forall_of_frequently
    (fun j => (freq (φ j)).and_eventually (bands j))
  refine ⟨φ, κ, hφ, hκ, fun j => (picked j).1.2, ?_⟩
  intro Y
  have times : Tendsto (fun j => ((Y (some j)).time : ℝ)) atTop (𝓝 (z.time : ℝ)) :=
    tendsto_const_nhds.congr (fun j => (picked j).1.1.symm)
  have vanish : Tendsto (fun j => (r j : ℝ)) atTop (𝓝 0) := by
    simpa only [r, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast] using
      tendsto_one_div_add_atTop_nhds_zero_nat
  have small : Tendsto (fun j => 2 * (r j : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_zero, mul_zero] using
      ENNReal.Tendsto.const_mul (a := 2) (ENNReal.tendsto_ofReal vanish) (Or.inr (by norm_num))
  exact pointConvergesWithin_of_eventually_kernelWindowGood (C.reindex (Option.map κ))
    (fun o => (Y o).time) (fun o => (Y o).time.2) (fun o => (Y o).point) times
    (fun j => Icc (a j) (b j)) exhaustive (fun j => 2 * (r j : ℝ≥0∞)) small
    (.of_forall fun j => (picked j).2)

end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeWeightedPatch

/-! # One radius for the complete finite partition -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Sum the weighted errors and patch the log jets, using the
constant zero jet when the corresponding weight vanishes. -/
def nativePatchSumContract : Prop :=
  ∀ {G R : Type*} [MeasurableSpace G] [MetricSpace R] [MeasurableSpace R]
    (j : G → R) (ρ : Measure G) (d : G → ℝ) (F N : Set R) (n : ℕ)
    (w : Fin n → R → ℝ) (T : Fin n → ℝ → R → ℝ),
    (∀ x ∈ N, (∀ i, 0 ≤ w i x) ∧ (∑ i, w i x) = 1) →
    (∀ i, nativePatchEstimates j (ρ.restrict (j ⁻¹' N)) d F (w i) (T i)) →
    let W := fun r x => ∑ i, w i x * T i r x
    ∃ (C : ℝ) (e : ℝ → ℝ) (U : Fin n → ℝ → R → ℝ), 0 < C ∧
      Tendsto e (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), Measurable (W r) ∧ ContinuousOn (W r) F ∧
        (∀ x ∈ N, ∀ p ∈ F, dist x p ≤ r → |W r x - W r p| ≤ C / r * dist x p) ∧
        (∀ x ∈ N, (∀ i, 0 ≤ w i x) ∧ (∑ i, w i x) = 1 ∧
          ∀ v ≤ Real.log (Real.sqrt r), W (Real.exp v) x = ∑ i, w i x * U i v x) ∧
        (∀ i, IntegrableOn (fun x => w i (j x) * (d x - U i (Real.log r) (j x)) ^ 2)
          (j ⁻¹' N) ρ) ∧
        (∑ i, ∫ x in j ⁻¹' N, w i (j x) * (d x - U i (Real.log r) (j x)) ^ 2 ∂ρ) ≤
          C * r ^ 2 ∧
        ∀ x ∈ N, ∀ p ∈ F, dist x p ≤ r → ∀ i, ∃ (V da db ddb : ℝ → ℝ) (B : ℝ),
          V (Real.log (Real.sqrt r)) - V (Real.log r) ≤ e r ∧
          ∀ v ≤ Real.log (Real.sqrt r), HasDerivAt (fun t => U i t x) (da v) v ∧
            HasDerivAt V (db v) v ∧ HasDerivAt db (ddb v) v ∧
            V v ≤ B ∧ da v ^ 2 ≤ C * ddb v

private theorem continuous_on_of_anchor {R : Type*} [MetricSpace R] (g : R → ℝ)
    (F : Set R) (C r : ℝ) (hr : 0 < r)
    (h : ∀ x, ∀ p ∈ F, dist x p ≤ r → |g x - g p| ≤ C * dist x p) : ContinuousOn g F := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun x => C * dist x p) (𝓝 p) (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp (tendsto_id (α := R) (x := 𝓝 p))).const_mul C
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards [Metric.ball_mem_nhds p hr] with x hx
  exact (Real.dist_eq _ _).trans_le (h x p hp (Metric.mem_ball.mp hx).le)

/-- Add the actual chart constants. A chart with zero weight
at a point can use a constant log path there without changing
either the sum or the weighted squared error. -/
theorem native_patch_sum : nativePatchSumContract := by
  intro G R _ _ _ j ρ d F N n w T hw hp W
  unfold nativePatchEstimates at hp
  choose D e h using hp
  let C := 1 + ∑ i, D i
  let E := fun r => ∑ i, e i r
  let U := fun i t x => if w i x = 0 then 0 else T i (Real.exp t) x
  have hsum : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => (h i).1.le
  have hC : 1 ≤ C := le_add_of_nonneg_right hsum
  have hD : (∑ i, D i) ≤ C := le_add_of_nonneg_left zero_le_one
  refine ⟨C, E, U, zero_lt_one.trans_le hC, ?_, ?_⟩
  · simpa [E] using tendsto_finsetSum Finset.univ (fun i _ => (h i).2.1)
  filter_upwards [Filter.eventually_all.mpr (fun i => (h i).2.2),
    self_mem_nhdsWithin] with r ht hr
  change 0 < r at hr
  have he (i) : e i r ≤ E r :=
    Finset.single_le_sum (f := fun i => e i r) (fun i _ => (ht i).1) (Finset.mem_univ i)
  have hm : Measurable (W r) := by
    unfold W
    exact Finset.measurable_sum _ fun i _ => (ht i).2.1
  have hb (x) (p) (hpf : p ∈ F) (hxp : dist x p ≤ r) :
      |W r x - W r p| ≤ C / r * dist x p := by
    unfold W
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine (Finset.sum_le_sum fun i _ => ((ht i).2.2.2.2 x p hpf hxp).1).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD hr.le) dist_nonneg
  have hu (i) :
      (fun x => w i (j x) * (d x - U i (Real.log r) (j x)) ^ 2) =
      (fun x => w i (j x) * (d x - T i r (j x)) ^ 2) := by
    funext x
    by_cases hx : w i (j x) = 0 <;> simp [U, hx, Real.exp_log hr]
  refine ⟨hm, continuous_on_of_anchor _ F _ r hr hb, fun x _ => hb x, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨(hw x hx).1, (hw x hx).2, fun t _ => Finset.sum_congr rfl fun i _ => ?_⟩
    by_cases hi : w i x = 0 <;> simp [U, hi]
  · intro i
    rw [hu]
    exact (ht i).2.2.1
  · simp_rw [hu]
    refine (Finset.sum_le_sum fun i _ => (ht i).2.2.2.1).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hD (sq_nonneg _)
  · intro x _ p hpf hxp i
    by_cases hi : w i x = 0
    · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, ?_, ?_⟩
      · simpa only [sub_zero] using (ht i).1.trans (he i)
      intro v _
      simp only [U, hi, ite_true]
      exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _,
        le_rfl, by simp⟩
    obtain ⟨V, da, db, ddb, B, hd, hj⟩ := ((ht i).2.2.2.2 x p hpf hxp).2 hi
    refine ⟨V, da, db, ddb, B, hd.trans (he i), ?_⟩
    intro v hv
    obtain ⟨ha, hb, hc, hB, hh⟩ := hj v hv
    refine ⟨by simpa [U, hi] using ha, hb, hc, hB, ?_⟩
    have hdd : 0 ≤ ddb v := (by positivity : 0 ≤ 2 * da v ^ 2).trans hh
    exact (show da v ^ 2 ≤ ddb v by linarith [sq_nonneg (da v)]).trans
      (le_mul_of_one_le_left hdd hC)

end DifferentialGeometry.PDE.RicciFlow
end

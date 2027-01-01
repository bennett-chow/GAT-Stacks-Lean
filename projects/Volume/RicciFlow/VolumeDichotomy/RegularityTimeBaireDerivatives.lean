/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeBaireCover
import RicciFlow.VolumeDichotomy.RegularityTimeBaireSecond

/-! # Recovering genuine derivative bounds from the closed difference cover -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- At an interior spatial point, the literal first-difference bound controls
the actual Frechet derivative. No continuity of that derivative in time enters. -/
theorem regularityTimeDifferenceBoundSet_fderiv_le
    {T E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : T → E → ℝ} {K : Set E} {m : ℕ} {t : T}
    (ht : t ∈ regularityTimeDifferenceBoundSet u K m)
    {x : E} (hx : x ∈ interior K) : ‖fderiv ℝ (u t) x‖ ≤ m := by
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  have hc := mem_iInter.mp ht ⟨x, interior_subset hx⟩
  have heq : x+(y-x) = y := by abel
  have hh : |u t (x+(y-x))-u t x| ≤ m*‖y-x‖ :=
    mem_iInter.mp hc.1.2 ⟨y-x, by simpa only [heq] using hy⟩
  simpa only [heq, Real.norm_eq_abs] using hh

/-- Centered second differences control the genuine second derivative along
every spatial line at an interior point, uniformly on each closed time set. -/
theorem regularityTimeDifferenceBoundSet_second_directional_le
    {T E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : T → E → ℝ} {K : Set E} {m : ℕ} {t : T}
    (ht : t ∈ regularityTimeDifferenceBoundSet u K m)
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u t)) {x : E} (hx : x ∈ interior K) (v : E) :
    |deriv (deriv (fun h : ℝ => u t (x+h • v))) 0| ≤ m*‖v‖^2 := by
  let d : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdn (n : ℕ) : 0 < d n := by dsimp only [d]; positivity
  have hline : ContDiff ℝ 2 (fun h : ℝ => u t (x+h • v)) :=
    (hu.of_le (by simp)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hp : Tendsto (fun n => x+d n • v) atTop (𝓝 x) := by
    simpa only [zero_smul, add_zero] using
      ((tendsto_const_nhds (x := x)).add (hd.smul (tendsto_const_nhds (x := v))))
  have hn : Tendsto (fun n => x-d n • v) atTop (𝓝 x) := by
    simpa only [zero_smul, sub_zero] using
      ((tendsto_const_nhds (x := x)).sub (hd.smul (tendsto_const_nhds (x := v))))
  apply le_of_tendsto (tendsto_centered_second_difference hline).abs
  filter_upwards [hp.eventually (mem_interior_iff_mem_nhds.mp hx),
    hn.eventually (mem_interior_iff_mem_nhds.mp hx)] with n hn₁ hn₂
  have hc := mem_iInter.mp ht ⟨x, interior_subset hx⟩
  have hh : |u t (x+d n • v)-2*u t x+u t (x-d n • v)| ≤
      m*‖d n • v‖^2 := mem_iInter.mp hc.2 ⟨d n • v, hn₁, hn₂⟩
  have hb : |u t (x+d n • v)-2*u t x+u t (x-d n • v)| ≤
      m*(d n)^2*‖v‖^2 := by
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc] using hh
  simp only [zero_smul, add_zero]
  change |(u t (x+d n • v)-2*u t x+u t (x+(-d n) • v))/(d n)^2| ≤ m*‖v‖^2
  rw [abs_div, abs_of_pos (sq_pos_of_pos (hdn n))]
  apply (div_le_iff₀ (sq_pos_of_pos (hdn n))).mpr
  simpa only [neg_smul, ← sub_eq_add_neg, mul_assoc, mul_comm, mul_left_comm] using hb

end RicciFlow.VolumeDichotomy

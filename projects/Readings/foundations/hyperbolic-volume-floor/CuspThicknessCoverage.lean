/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finding the last thick point

We compute the volume of the surrounding cusp slab, bound the depth of a
thick point, and give the separation and selection steps in a persistent
family of charts. Geometric compactness and stabilization enter separately.
-/

set_option autoImplicit false
noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal Interval

namespace RicciFlow.Geometrization.CuspThicknessCoverage

/-- Slab volume at height s, divided by the cube of the model curvature radius two. -/
def slabRatio (A s : ℝ) : ℝ :=
  (∫ u in s - 2..s + 2, A * Real.exp (-u)) / 8

/-- The fixed-radius window in a curvature -1/4 cusp has this exact volume ratio. -/
theorem slabRatio_eq (A s : ℝ) :
    slabRatio A s = (A * (Real.exp 2 - Real.exp (-2)) / 8) * Real.exp (-s) := by
  rw [slabRatio, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg Real.exp, integral_exp]
  rw [show -(s - 2) = -s + 2 by ring, show -(s + 2) = -s + -2 by ring]
  simp only [Real.exp_add]
  ring

/-- Bounding the actual ball by the slab bounds the height of a thick center. -/
theorem thick_height_le_log {A s ratio w : ℝ} (hA : 0 < A) (hw : 0 < w)
    (hthick : w ≤ ratio) (hslab : ratio ≤ slabRatio A s) :
    s ≤ Real.log ((A * (Real.exp 2 - Real.exp (-2)) / 8) / w) := by
  set C := A * (Real.exp 2 - Real.exp (-2)) / 8
  have epos : Real.exp (-2) < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  apply (Real.le_log_iff_exp_le (div_pos hC hw)).mpr
  apply (le_div_iff₀ hw).mpr
  have product := (hthick.trans hslab).trans_eq (slabRatio_eq A s)
  change w ≤ C * Real.exp (-s) at product
  have hdiv : w ≤ C / Real.exp s := by
    simpa only [Real.exp_neg, div_eq_mul_inv] using product
  have bound := (le_div_iff₀ (Real.exp_pos s)).mp hdiv
  simpa [mul_comm] using bound

/-- Any fixed constant plus log(r) is eventually less than half the chart radius r. -/
theorem log_depth_fits (D : ℝ) :
    ∀ᶠ r : ℝ in atTop, D + Real.log r < r / 2 := by
  have hlog : Tendsto (fun r : ℝ => Real.log r / r) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hD : Tendsto (fun r : ℝ => D / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsum : Tendsto (fun r : ℝ => (D + Real.log r) / r) atTop (𝓝 0) := by
    simpa [add_div] using hD.add hlog
  filter_upwards [hsum.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_gt_atTop (0 : ℝ)] with r hsmall hr
  have h := (div_lt_iff₀ hr).mp hsmall
  linarith

/-- One distant late observation for each integer radius gives a single escaping sequence. -/
theorem escaping_observations {X : Type*} (time : X → ℝ) (separation : X → ℝ≥0∞)
    (eligible : Set X) (h : ∀ n : ℕ, ∃ x ∈ eligible, n ≤ time x ∧ n ≤ separation x) :
    ∃ x : ℕ → X, (∀ n, x n ∈ eligible) ∧ Tendsto (time ∘ x) atTop atTop ∧
      Tendsto (separation ∘ x) atTop (𝓝 ⊤) := by
  choose x hmem htime hsep using h
  refine ⟨x, hmem, tendsto_atTop_mono (fun n => htime n) tendsto_natCast_atTop_atTop, ?_⟩
  apply ENNReal.tendsto_nhds_top
  intro n
  filter_upwards [eventually_gt_atTop n] with i hi
  exact (Nat.cast_lt.mpr hi).trans_le (hsep i)

/-- Moving a mark a uniformly bounded distance preserves escape, even across components. -/
theorem remark_still_escapes {M : ℕ → Type*} [∀ n, PseudoEMetricSpace (M n)]
    (p q old : ∀ n, M n) (D : ℕ) (hD : ∀ n, edist (p n) (q n) ≤ D)
    (hfar : Tendsto (fun n => edist (p n) (old n)) atTop (𝓝 ⊤)) :
    Tendsto (fun n => edist (q n) (old n)) atTop (𝓝 ⊤) := by
  apply ENNReal.tendsto_nhds_top
  intro k
  filter_upwards [ENNReal.tendsto_nhds_top_iff_nat.mp hfar (D + k)] with n hn
  by_contra! h
  have htotal := (edist_triangle (p n) (q n) (old n)).trans (add_le_add (hD n) h)
  exact hn.not_ge (by simpa using htotal)

/-- A continuous mark on a connected time domain stays outside a moving core if it
starts outside and its spacetime track avoids the core's frontier. -/
theorem cannot_cross {I X : Type*} [TopologicalSpace I] [PreconnectedSpace I]
    [TopologicalSpace X] (f : I → X) (hf : Continuous f) (core : Set X)
    (i₀ : I) (outside : f i₀ ∉ core) (avoids : ∀ i, f i ∉ frontier core) :
    ∀ i, f i ∉ core := by
  have hfront : frontier (f ⁻¹' core) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun i hi => avoids i (hf.frontier_preimage_subset core hi)
  rcases frontier_eq_empty_iff.mp hfront with hempty | hfull
  · exact fun i hi => (hempty ▸ (show i ∈ f ⁻¹' core from hi)).elim
  · exact (outside (show i₀ ∈ f ⁻¹' core from hfull ▸ mem_univ i₀)).elim

/-- Fixed accuracies that hold for all late real times can be realized by one
nondecreasing integer stage tending to infinity. The selected accuracy holds at
each sufficiently late time, with no monotonicity assumed of the properties. -/
theorem late_stages (P : ℕ → ℝ → Prop) (h : ∀ n, ∀ᶠ t in atTop, P n t) :
    ∃ stage : ℝ → ℕ, Monotone stage ∧ Tendsto stage atTop atTop ∧
      ∀ᶠ t in atTop, P (stage t) t := by
  classical
  choose T hT using fun n => eventually_atTop.1 (h n)
  let stage (t : ℝ) := Nat.findGreatest (fun n => T n ≤ t) ⌊t⌋₊
  refine ⟨stage, ?_, ?_, ?_⟩
  · intro t u htu
    exact Nat.findGreatest_mono (fun _ ht => ht.trans htu) (Nat.floor_mono htu)
  · apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop (T n),
      (tendsto_nat_floor_atTop (α := ℝ)).eventually_ge_atTop n] with t ht hn
    exact Nat.le_findGreatest hn ht
  · filter_upwards [eventually_ge_atTop (T 0)] with t ht
    apply hT (stage t) t
    exact Nat.findGreatest_spec (P := fun n => T n ≤ t) (Nat.zero_le ⌊t⌋₊) ht

/-- The single reciprocal choice is positive, nonincreasing, and tends to zero. -/
theorem accuracy_from_stage (stage : ℝ → ℕ) (hm : Monotone stage)
    (hf : Tendsto stage atTop atTop) :
    (∀ t, 0 < 1 / ((stage t : ℝ) + 1)) ∧
    Antitone (fun t => 1 / ((stage t : ℝ) + 1)) ∧
    Tendsto (fun t => 1 / ((stage t : ℝ) + 1)) atTop (𝓝 0) := by
  refine ⟨fun _ => by positivity, ?_, tendsto_one_div_add_atTop_nhds_zero_nat.comp hf⟩
  intro t u htu
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add (Nat.cast_le.mpr (hm htu)) le_rfl

#print axioms slabRatio_eq
#print axioms thick_height_le_log
#print axioms log_depth_fits
#print axioms escaping_observations
#print axioms remark_still_escapes
#print axioms cannot_cross
#print axioms late_stages
#print axioms accuracy_from_stage

end RicciFlow.Geometrization.CuspThicknessCoverage

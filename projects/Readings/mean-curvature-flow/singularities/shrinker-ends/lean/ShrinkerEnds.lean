/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Far translates of a shrinking surface

The smooth compactness and geometric hypotheses are supplied in the book.
The proofs below use the ambient Hilbert space, scalar estimates, and
topological consequences of local information about the limiting directions.
-/

open Filter TopologicalSpace
open scoped Topology RealInnerProductSpace

namespace RicciFlow.MeanCurvature

-- BEGIN READER ends_zoom
theorem ends_zoom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) (r : ℝ) (hr : 0 < r) :
    r⁻¹ • (r • x - v) = x - r⁻¹ • v := by
  rw [smul_sub, inv_smul_smul₀ hr.ne']
-- END READER ends_zoom

-- BEGIN READER ends_ray
theorem ends_ray {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) (r b : ℝ) (hr : 0 < r) :
    r⁻¹ • ((1 + r * b) • (v + r • x) - v) = (1 + r * b) • x + b • v := by
  rw [smul_add, add_smul, one_smul, smul_comm (1 + r * b) r x, mul_smul]
  have key : v + r • b • v + r • (1 + r * b) • x - v =
      r • ((1 + r * b) • x + b • v) := by
    rw [smul_add]
    abel
  rw [key, inv_smul_smul₀ hr.ne']
-- END READER ends_ray

-- BEGIN READER ends_parabolic
theorem ends_parabolic (r b t : ℝ) (hr : 0 < r) :
    (1 + r * b) ^ 2 * (r ^ 2 * t) / r ^ 2 = (1 + r * b) ^ 2 * t := by
  field_simp
-- END READER ends_parabolic

-- BEGIN READER ends_direction
theorem ends_direction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) (unit : ‖v‖ = 1) :
    ⟪x - ⟪x, v⟫ • v, v⟫ = 0 := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, unit]
  ring
-- END READER ends_direction

-- BEGIN READER ends_nearest
theorem ends_nearest {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) (unit : ‖v‖ = 1) (a : ℝ) :
    ‖x - a • v‖ ^ 2 = ‖x - ⟪x, v⟫ • v‖ ^ 2 + (a - ⟪x, v⟫) ^ 2 := by
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    unit, mul_one, sq_abs]
  ring
-- END READER ends_nearest

-- BEGIN READER ends_transverse
theorem ends_transverse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z v : E) (unit : ‖v‖ = 1) (length : ‖z‖ = 1)
    (perp : ⟪z, v⟫ = 0) (b : ℝ) : 1 ≤ ‖z - b • v‖ := by
  have h := ends_nearest z v unit b
  rw [perp, zero_smul, sub_zero, length] at h
  nlinarith [norm_nonneg (z - b • v), sq_nonneg (b - 0)]
-- END READER ends_transverse

-- BEGIN READER ends_isolate
theorem ends_isolate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w v : E) (uw : ‖w‖ = 1) (uv : ‖v‖ = 1) (near : ‖w - v‖ < 1)
    (diff : w ≠ v) : 0 < ‖w - ⟪w, v⟫ • v‖ := by
  apply norm_pos_iff.mpr
  intro h
  have e := sub_eq_zero.mp h
  have a := congrArg norm e
  rw [uw, norm_smul, Real.norm_eq_abs, uv, mul_one] at a
  have b := norm_sub_sq_real w v
  rw [uw, uv] at b
  have hp : 0 < ⟪w, v⟫ := by nlinarith [norm_nonneg (w - v)]
  rw [abs_of_pos hp] at a
  rw [← a, one_smul] at e
  exact diff e
-- END READER ends_isolate

-- BEGIN READER ends_last
theorem ends_last (u : ℕ → ℝ) (r : ℕ → ℝ) (C : ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (bound : ∀ i, |u i| ≤ C * (r i) ^ 2) :
    Tendsto u atTop (𝓝 0) := by
  have h : Tendsto (fun i => C * r i ^ 2) atTop (𝓝 0) := by
    simpa using (hr.pow 2).const_mul C
  exact squeeze_zero_norm (fun i => by rw [Real.norm_eq_abs]; exact bound i) h
-- END READER ends_last

-- BEGIN READER ends_vanish
theorem ends_vanish (F : ℝ → ℝ) (h : Tendsto F (𝓝[>] 0) (𝓝 0))
    (lower : ∀ r, 0 < r → 1 ≤ F r) : False := by
  have h1 : (1 : ℝ) ≤ 0 := by
    apply ge_of_tendsto h
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact lower r hr
  exact not_le.mpr zero_lt_one h1
-- END READER ends_vanish

-- BEGIN READER ends_radius
theorem ends_radius (R : ℝ) (pos : 0 < R) (shrinks : 1 / R = R / 2) :
    R = Real.sqrt 2 := by
  have h : R ^ 2 = 2 := by
    field_simp at shrinks
    nlinarith
  rw [← h, Real.sqrt_sq pos.le]
-- END READER ends_radius

-- BEGIN READER ends_bound
theorem ends_bound (D d K T : ℝ) (pos : 0 < D) (upper : d ≤ K)
    (small : |T| ≤ K) (large : K < D) :
    d / D < 1 ∧ |T / D ^ 2| ≤ K / D ^ 2 := by
  constructor
  · exact (div_lt_one pos).2 (upper.trans_lt large)
  · rw [abs_div, abs_of_pos (pow_pos pos 2)]
    exact div_le_div_of_nonneg_right small (sq_nonneg D)
-- END READER ends_bound

-- BEGIN READER ends_dichotomy
theorem ends_dichotomy (d : ℕ → ℝ) :
    Tendsto d atTop atTop ∨ ∃ K : ℝ, ∃ n : ℕ → ℕ,
      StrictMono n ∧ ∀ i, d (n i) ≤ K := by
  by_cases h : Tendsto d atTop atTop
  · exact Or.inl h
  right
  rw [tendsto_atTop] at h
  push Not at h
  obtain ⟨K, hK⟩ := h
  obtain ⟨n, hn, low⟩ := extraction_of_frequently_atTop hK
  exact ⟨K, n, hn, fun i => (low i).le⟩
-- END READER ends_dichotomy

-- BEGIN READER ends_height
theorem ends_height (R C u : ℝ) (pos : 0 < R) (time : |u| ≤ C * R⁻¹ ^ 2) :
    |R * u| ≤ C / R := by
  rw [abs_mul, abs_of_pos pos]
  exact (mul_le_mul_of_nonneg_left time pos.le).trans_eq (by field_simp)
-- END READER ends_height

-- BEGIN READER ends_decay
theorem ends_decay (R C u : ℝ) (k : ℕ) (pos : 0 < R)
    (profile : |u| ≤ C * R⁻¹ ^ 2) :
    |R * u / R ^ k| ≤ C / R ^ (k + 1) := by
  rw [abs_div, abs_of_pos (pow_pos pos k), pow_succ', ← div_div]
  exact div_le_div_of_nonneg_right (ends_height R C u pos profile) (pow_pos pos k).le
-- END READER ends_decay

/-- A Taylor remainder on the closed interval of backward times, in the
unscaled coordinates on the end. The bound is for one fixed normal fiber. -/
-- BEGIN READER ends_taylor
theorem ends_taylor (n : ℕ) (R b C : ℝ) (pos : 0 < R) (window : R⁻¹ ^ 2 ≤ b)
    (f : ℝ → ℝ) (smooth : ContDiffOn ℝ (n + 1) f (Set.Icc 0 b))
    (bound : ∀ y ∈ Set.Icc 0 b, ‖iteratedDerivWithin (n + 1) f (Set.Icc 0 b) y‖ ≤ C) :
    |R * f (R⁻¹ ^ 2) - R * taylorWithinEval f n (Set.Icc 0 b) 0 (R⁻¹ ^ 2)| ≤
      C / (n.factorial : ℝ) / R ^ (2 * n + 1) := by
  have hp : 0 ≤ R⁻¹ ^ 2 := sq_nonneg _
  have h := taylor_mean_remainder_bound (n := n) (hp.trans window) smooth ⟨hp, window⟩ bound
  rw [Real.norm_eq_abs, sub_zero] at h
  rw [← mul_sub, abs_mul, abs_of_pos pos]
  refine (mul_le_mul_of_nonneg_left h pos.le).trans_eq ?_
  rw [← pow_mul, inv_pow, Nat.mul_succ, pow_add, pow_succ]
  have fact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  rw [pow_succ]
  ring
-- END READER ends_taylor

/-- Substitute the first two backward time derivatives of a scalar normal graph.
The geometric formulas for these derivatives are hypotheses. -/
-- BEGIN READER ends_cubic
theorem ends_cubic (R b h j : ℝ) (pos : 0 < R) (f : ℝ → ℝ) (zero : f 0 = 0)
    (speed : iteratedDerivWithin 1 f (Set.Icc 0 b) 0 = -h)
    (accel : iteratedDerivWithin 2 f (Set.Icc 0 b) 0 = j) :
    R * taylorWithinEval f 2 (Set.Icc 0 b) 0 (R⁻¹ ^ 2) =
      -h / R + j / (2 * R ^ 3) := by
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
    zero, speed, accel, smul_eq_mul, smul_eq_mul]
  norm_num [Nat.factorial]
  field_simp
-- END READER ends_cubic

-- BEGIN READER ends_patch
theorem ends_patch {B F : Type*} (P : B → F → Prop)
    (localGraphs : ∀ x, ∃! y, P x y) :
    ∃! f : B → F, {p : B × F | P p.1 p.2} = {p | p.2 = f p.1} := by
  choose f hf using fun x => (localGraphs x).exists
  refine ⟨f, ?_, ?_⟩
  · ext ⟨x, y⟩
    change P x y ↔ y = f x
    exact ⟨fun hy => (localGraphs x).unique hy (hf x), fun h => h.symm ▸ hf x⟩
  · intro g hg
    funext x
    have h : (x, f x) ∈ {p : B × F | P p.1 p.2} := hf x
    rw [hg] at h
    exact (show f x = g x from h).symm
-- END READER ends_patch

-- BEGIN READER ends_finite
theorem ends_finite {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    (tag : X → I) (onto : Function.Surjective tag)
    (openPieces : ∀ i, IsOpen {x | tag x = i}) : Finite I := by
  classical
  have cover : (Set.univ : Set X) ⊆ ⋃ i, {x | tag x = i} := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨tag x, rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ openPieces cover
  have all : ∀ i, i ∈ s := by
    intro i
    obtain ⟨x, rfl⟩ := onto i
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨mem, eq⟩ := Set.mem_iUnion.mp hj
    exact (show tag x = j from eq).symm ▸ mem
  exact (Set.finite_univ_iff.mp (s.finite_toSet.subset fun i _ => all i))
-- END READER ends_finite

end RicciFlow.MeanCurvature

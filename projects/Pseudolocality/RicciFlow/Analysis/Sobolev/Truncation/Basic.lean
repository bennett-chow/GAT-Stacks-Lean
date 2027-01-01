/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Linarith

/-! # Bounded level truncations and their retained support -/
noncomputable section
open Set
namespace RicciFlow.Analysis.Sobolev

/-- The nonnegative part above level `a`, capped at the width `b - a`. -/
def levelTruncation (a b t : ℝ) : ℝ := min (max (t - a) 0) (b - a)

/-- The level truncation is nonnegative and bounded by the width. -/
theorem levelTruncation_bounds {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    0 ≤ levelTruncation a b t ∧ levelTruncation a b t ≤ b - a := by
  exact ⟨le_min (le_max_right _ _) (sub_nonneg.mpr hab), min_le_right _ _⟩

/-- The lower and upper plateaus, including both threshold faces. -/
theorem levelTruncation_plateaus {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    (t ≤ a → levelTruncation a b t = 0) ∧
      (b ≤ t → levelTruncation a b t = b - a) := by
  constructor
  · intro h
    simp [levelTruncation, max_eq_right (sub_nonpos.mpr h), min_eq_left (sub_nonneg.mpr hab)]
  · intro h
    exact min_eq_right (le_trans (sub_le_sub_right h a) (le_max_left _ _))

/-- Scalar clipping does not increase the Lipschitz constant. -/
theorem lipschitzWith_levelTruncation (a b : ℝ) : LipschitzWith 1 (levelTruncation a b) := by
  have h : LipschitzWith 1 (fun t : ℝ => t - a) := by
    intro x y
    simp [edist_dist, Real.dist_eq]
  exact (h.max_const 0).min_const (b - a)

/-- Level truncation preserves local Lipschitz regularity on arbitrary sets. -/
theorem locallyLipschitzOn_levelTruncation {X : Type*} [PseudoEMetricSpace X]
    {S : Set X} {f : X → ℝ} (hf : LocallyLipschitzOn S f) (a b : ℝ) :
    LocallyLipschitzOn S (fun x => levelTruncation a b (f x)) := by
  rw [locallyLipschitzOn_iff_restrict]
  exact (lipschitzWith_levelTruncation a b).locallyLipschitz.comp hf.restrict

/-- A nonnegative lower level makes truncation preserve compact support. -/
theorem hasCompactSupport_levelTruncation {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : HasCompactSupport f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    HasCompactSupport (fun x => levelTruncation a b (f x)) :=
  hf.comp_left ((levelTruncation_plateaus hab 0).1 ha)

/-- The closed support retains the lower threshold face; any strictly smaller
level therefore supplies the open buffer needed for support-preserving smoothing. -/
theorem tsupport_levelTruncation_subset {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    tsupport (fun x => levelTruncation a b (f x)) ⊆ {x | a ≤ f x} := by
  apply closure_minimal _ (isClosed_le continuous_const hf)
  intro x hx
  by_contra hn
  exact hx ((levelTruncation_plateaus hab (f x)).1 (not_le.mp hn).le)

end RicciFlow.Analysis.Sobolev

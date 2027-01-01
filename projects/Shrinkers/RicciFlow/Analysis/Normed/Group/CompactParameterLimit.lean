/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Order.Filter.Finite

/-!
# Compact-input uniformity from a common Lipschitz estimate

Only the compact image of the input observation map is needed. The index of
actual inputs need not carry a norm or a topology, and the output-parameter set
need not be compact. Strong convergence is already uniform in that parameter.
-/

set_option autoImplicit false
open Set Filter
open scoped Topology
namespace DifferentialGeometry.Analysis
variable {A P S F : Type*} [NormedAddCommGroup F]

/-- An eventual common Lipschitz bound and fixed-input convergence, uniform in
an auxiliary parameter, imply convergence uniform over a compact input image.
This does not assert uniform convergence on a bounded noncompact input set. -/
theorem eventually_uniform_norm_sub_lt_of_isCompact_range
    {l : Filter A} (f : P → F) (T : A → S → P → F) (hc : IsCompact (range f))
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ᶠ a in l, ∀ s p q, ‖T a s p - T a s q‖ ≤ L * ‖f p - f q‖)
    (hstrong : ∀ p, ∀ ε > 0, ∀ᶠ a in l, ∀ s, ‖T a s p - f p‖ < ε) :
    ∀ ε > 0, ∀ᶠ a in l, ∀ s p, ‖T a s p - f p‖ < ε := by
  classical
  intro ε hε
  let δ := ε / (2 * (L + 1))
  have hLp : 0 < L + 1 := by linarith
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hLp)
  obtain ⟨t, htr, ht, hcover⟩ := hc.finite_cover_balls hδ
  let : Fintype t := ht.fintype
  choose r hr using (fun x : t => htr x.property)
  have he : ∀ᶠ a in l, ∀ x : t, ∀ s, ‖T a s (r x) - f (r x)‖ < ε / 2 :=
    eventually_all.mpr (fun x => hstrong (r x) (ε / 2) (half_pos hε))
  filter_upwards [he, hbound] with a ha hb s p
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hcover (mem_range_self p))
  obtain ⟨hxt, hx⟩ := mem_iUnion.mp hx
  let k : t := ⟨x, hxt⟩
  have hd : ‖f p - f (r k)‖ < δ := by
    rw [hr k]
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have ht₁ := norm_sub_le_norm_sub_add_norm_sub (T a s p) (T a s (r k)) (f p)
  have ht₂ := norm_sub_le_norm_sub_add_norm_sub (T a s (r k)) (f (r k)) (f p)
  have hs := ha k s
  have hl := hb s p (r k)
  have heq : (L + 1) * δ = ε / 2 := by
    dsimp only [δ]
    field_simp
  have hsmall : (L + 1) * ‖f p - f (r k)‖ < ε / 2 := by
    rw [← heq]
    exact mul_lt_mul_of_pos_left hd hLp
  rw [norm_sub_rev (f (r k)) (f p)] at ht₂
  linarith

end DifferentialGeometry.Analysis

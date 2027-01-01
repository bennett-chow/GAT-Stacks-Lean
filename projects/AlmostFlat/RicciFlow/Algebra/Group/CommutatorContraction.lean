/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Hongzhou Lin, Bennett Chow (Codex-assisted)
-/
/-
Adapted from Hongzhou Lin's Apache-2.0-licensed
DifferentialGeometry/Topology/Algebra/Group/CommutatorContraction.lean,
qinz1yang/differential-geometry commit fd2f07fba4c6c102ba626c59153ad98da8f0d442.
The upstream portions retain their Apache 2.0 license; the notice above concerns
new contributions only. This version allows any contraction factor in [0, 1).
-/
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Nilpotence from contraction of commutators

A generating set with bounded size, a contraction estimate for small commutators,
and a positive size gap at the identity imply nilpotence of the whole group.
The size function need not come from a metric or be continuous.
-/

noncomputable section

open Set Filter
open scoped Topology commutatorElement

namespace Group

section Generators

variable {G : Type*} [Group G]

private theorem mem_upperCentralSeries_succ_of_generators (S : Set G)
    (hgen : Subgroup.closure S = ⊤) {x : G} {k : ℕ}
    (hx : ∀ s ∈ S, ⁅x, s⁆ ∈ Subgroup.upperCentralSeries G k) :
    x ∈ Subgroup.upperCentralSeries G (k + 1) := by
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  intro y
  have hy : y ∈ Subgroup.closure S := by rw [hgen]; trivial
  refine Subgroup.closure_induction (fun s hs => hx s hs) ?_ ?_ ?_ hy
  · simp only [commutatorElement_one_right]
    exact Subgroup.one_mem _
  · intro a b _ _ ha hb
    rw [commutatorElement_mul_right_eq_mul_conj]
    simpa only [mul_assoc] using
      (Subgroup.upperCentralSeries G k).mul_mem ha
        ((inferInstance : (Subgroup.upperCentralSeries G k).Normal).conj_mem _ hb a)
  · intro a _ ha
    rw [commutatorElement_inv_right]
    simpa only [commutatorElement_inv, inv_inv] using
      (inferInstance : (Subgroup.upperCentralSeries G k).Normal).conj_mem
        ⁅x, a⁆⁻¹ ((Subgroup.upperCentralSeries G k).inv_mem ha) a⁻¹

theorem isNilpotent_of_commutator_contraction (d : G → ℝ) (S : Set G)
    (hgen : Subgroup.closure S = ⊤) {r q : ℝ} (hr : 0 < r)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hS : ∀ s ∈ S, d s ≤ r)
    (hcomm : ∀ a b, d a ≤ r → d b ≤ r → d ⁅a, b⁆ ≤ q * d a)
    (hsep : ∃ ε : ℝ, 0 < ε ∧ ∀ a, d a < ε → a = 1) :
    Group.IsNilpotent G := by
  obtain ⟨ε, hε, hsep⟩ := hsep
  have hlim : Tendsto (fun N : ℕ => r * q ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul r
  obtain ⟨N, hN⟩ := (hlim.eventually (isOpen_Iio.mem_nhds hε)).exists
  have hdepth : ∀ j : ℕ, j ≤ N → ∀ a : G, d a ≤ r * q ^ (N - j) →
      a ∈ Subgroup.upperCentralSeries G j := by
    intro j
    induction j with
    | zero =>
      intro _ a ha
      apply Subgroup.mem_bot.mpr
      exact hsep a (ha.trans_lt (by simpa only [Nat.sub_zero] using hN))
    | succ j ih =>
      intro hj a ha
      apply mem_upperCentralSeries_succ_of_generators S hgen
      intro s hs
      apply ih (by omega)
      have haR : d a ≤ r := ha.trans (by
        calc
          r * q ^ (N - (j + 1)) ≤ r * 1 := by
            gcongr
            exact pow_le_one₀ hq0 hq1.le
          _ = r := mul_one r)
      calc
        d ⁅a, s⁆ ≤ q * d a := hcomm a s haR (hS s hs)
        _ ≤ q * (r * q ^ (N - (j + 1))) :=
          mul_le_mul_of_nonneg_left ha hq0
        _ = r * q ^ (N - j) := by
          rw [show N - j = (N - (j + 1)) + 1 by omega, pow_succ]
          ring
  apply Group.IsNilpotent.mk
  refine ⟨N, top_unique ?_⟩
  rw [← hgen]
  apply (Subgroup.closure_le _).mpr
  intro s hs
  exact hdepth N le_rfl s (by simpa only [Nat.sub_self, pow_zero, mul_one] using hS s hs)

end Generators

end Group

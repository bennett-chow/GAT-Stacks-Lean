/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! # A common tail for uniformly bounded monotone scale profiles

Compactness on a countable grid selects all finite-scale limits. Their
monotone limit at infinity controls the entire real interval between any
fixed endpoints sufficiently far out, along the same subsequence.
-/
open Set Filter TopologicalSpace
open scoped Topology
namespace BryantBlueprint

/-- Simultaneous upper and lower control of every fixed compact tail interval.
The first cutoff is independent of the far endpoint. -/
theorem exists_scale_profile_subsequence {f : ℕ → ℝ → ℝ} {lo hi : ℝ}
    (hb : ∀ n r, 1 ≤ r → f n r ∈ Icc lo hi) (hm : ∀ n, AntitoneOn (f n) (Ici 1)) :
    ∃ (σ : ℕ → ℕ) (L : ℝ), StrictMono σ ∧ L ∈ Icc lo hi ∧
      ∀ ε > (0 : ℝ), ∃ m : ℕ, ∀ b : ℝ, ∀ᶠ n in atTop,
        ∀ r ∈ Icc ((m : ℝ) + 1) b, |f (σ n) r - L| < ε := by
  let X (n k : ℕ) : Icc lo hi :=
    ⟨f n ((k : ℝ)+1), hb n _ (le_add_of_nonneg_left (Nat.cast_nonneg k))⟩
  obtain ⟨y, σ, hσ, hlim⟩ := CompactSpace.tendsto_subseq X
  let g (k : ℕ) : ℝ := y k
  have hg (k : ℕ) : Tendsto (fun n => f (σ n) ((k : ℝ)+1)) atTop (𝓝 (g k)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hlim k)
  have hdom (k : ℕ) : (k : ℝ) + 1 ∈ Ici (1 : ℝ) := by
    change (1 : ℝ) ≤ k + 1
    exact le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hag : Antitone g := by
    intro i j hij
    exact le_of_tendsto_of_tendsto' (hg j) (hg i) (fun n =>
      hm _ (hdom i) (hdom j)
        (by exact_mod_cast Nat.add_le_add_right hij 1))
  have hbd : BddBelow (range g) := ⟨lo, fun _ ⟨k,he⟩ => he ▸ (y k).2.1⟩
  let L := ⨅ k, g k
  have hL : Tendsto g atTop (𝓝 L) := tendsto_atTop_ciInf hag hbd
  have hLR : L ∈ Icc lo hi := isClosed_Icc.mem_of_tendsto hL (Eventually.of_forall fun k => (y k).2)
  refine ⟨σ,L,hσ,hLR,?_⟩
  intro ε hε
  obtain ⟨m,hm'⟩ := (hL.eventually_lt_const (show L < L+ε by linarith)).exists
  refine ⟨m,fun b => ?_⟩
  obtain ⟨j,hj⟩ := exists_nat_gt b
  have hlo : L - ε < g j := (sub_lt_self _ hε).trans_le (ciInf_le hbd j)
  filter_upwards [(hg m).eventually_lt_const hm', (hg j).eventually_const_lt hlo] with n hn hn'
  intro r hr
  have hm₁ : (1 : ℝ) ≤ (m : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hr₁ : 1 ≤ r := hm₁.trans hr.1
  have hupper := hm (σ n) hm₁ hr₁ hr.1
  have hlow := hm (σ n) hr₁ (hdom j)
    (show r ≤ (j : ℝ)+1 by linarith [hr.2])
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

end BryantBlueprint

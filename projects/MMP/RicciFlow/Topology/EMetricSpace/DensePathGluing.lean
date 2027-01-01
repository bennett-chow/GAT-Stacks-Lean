/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.UnitInterval

/-!
# Global path bounds from a dense subset and local distance bounds

Perturb the vertices of an actual finite subdivision into the dense subset,
keeping endpoints fixed. The target triangle inequality and continuity of
ambient finite edge sums remove the perturbation error.
-/

open Set Filter
open scoped Topology unitInterval ENNReal NNReal

namespace EMetric

private theorem exists_dense_chain
    {X : Type*} [PseudoEMetricSpace X] {S : Set X} (hS : Dense S)
    (a b : S) {n : ℕ} (hn : 0 < n) (x : ℕ → X)
    (hx0 : x 0 = a) (hxn : x n = b)
    (V : ℕ → Set X) (hV : ∀ i, IsOpen (V i))
    (hxV : ∀ i < n, x i ∈ V i ∧ x (i + 1) ∈ V i)
    {r : ℝ≥0∞} (hr : (∑ i ∈ Finset.range n, edist (x i) (x (i + 1))) < r) :
    ∃ y : ℕ → S, y 0 = a ∧ y n = b ∧
      (∀ i < n, (y i : X) ∈ V i ∧ (y (i + 1) : X) ∈ V i) ∧
      (∑ i ∈ Finset.range n, edist (y i : X) (y (i + 1) : X)) < r := by
  classical
  let fix : (ℕ → X) → ℕ → X := fun v ↦ Function.update (Function.update v 0 a) n b
  have hfix : Continuous fix := (continuous_id.update 0 continuous_const).update n continuous_const
  have hfixx : fix x = x := by
    simp only [fix, ← hx0, ← hxn, Function.update_eq_self]
  have hcost : Continuous (fun v ↦ ∑ i ∈ Finset.range n,
      edist (fix v i) (fix v (i + 1))) :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp hfix).edist ((continuous_apply (i + 1)).comp hfix)
  have hnear : ∀ᶠ v in 𝓝 x, (∀ i ∈ Finset.range n,
      fix v i ∈ V i ∧ fix v (i + 1) ∈ V i) ∧
      (∑ i ∈ Finset.range n, edist (fix v i) (fix v (i + 1))) < r := by
    apply Filter.Eventually.and
    · apply (eventually_all_finset _).mpr
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have h₁ : ∀ᶠ v in 𝓝 x, fix v i ∈ V i :=
        (((continuous_apply i).comp hfix).tendsto x).eventually
          ((hV i).mem_nhds (by simpa only [Function.comp_apply, hfixx] using (hxV i hi').1))
      have h₂ : ∀ᶠ v in 𝓝 x, fix v (i + 1) ∈ V i :=
        (((continuous_apply (i + 1)).comp hfix).tendsto x).eventually
          ((hV i).mem_nhds (by simpa only [Function.comp_apply, hfixx] using (hxV i hi').2))
      exact h₁.and h₂
    · exact (hcost.tendsto x).eventually (Iio_mem_nhds (by simpa only [hfixx] using hr))
  have hd : Dense (Set.pi (univ : Set ℕ) fun _ ↦ S) := dense_pi _ fun _ _ ↦ hS
  obtain ⟨v, hvS, hv⟩ := ((mem_closure_iff_frequently.mp (hd x)).and_eventually hnear).exists
  let y : ℕ → S := fun i ↦ if hi : i = 0 then a else if hj : i = n then b
    else ⟨v i, hvS i (mem_univ i)⟩
  have hy (i : ℕ) : (y i : X) = fix v i := by
    by_cases hi : i = 0
    · subst i; simp [y, fix, Ne.symm (Nat.ne_of_gt hn)]
    · by_cases hj : i = n
      · subst i; simp [y, fix, Nat.ne_of_gt hn]
      · simp [y, fix, hi, hj]
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · simp [y]
  · simp [y, Nat.ne_of_gt hn]
  · intro i hi
    simpa only [hy] using hv.1 i (Finset.mem_range.mpr hi)
  · simpa only [hy] using hv.2

/-- Local ambient distance bounds on a dense subset give a global bound along each
continuous ambient path, with no added subdivision or perturbation error. -/
theorem edist_le_mul_eVariationOn_of_dense_local_bound
    {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {S : Set X} (hS : Dense S) (f : S → Y)
    (L : ℝ≥0) (hL : 0 < L)
    (hlocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ a b : S, (a : X) ∈ U → (b : X) ∈ U →
        edist (f a) (f b) ≤ (L : ℝ≥0∞) * edist (a : X) (b : X))
    {γ : unitInterval → X} (hγ : Continuous γ)
    (a b : S) (ha : γ 0 = a) (hb : γ 1 = b) :
    edist (f a) (f b) ≤ (L : ℝ≥0∞) * eVariationOn γ univ := by
  classical
  by_cases htop : eVariationOn γ univ = ⊤
  · simp [htop, ENNReal.coe_ne_zero.mpr (ne_of_gt hL)]
  choose U hU hxU hbound using hlocal
  have hcover : univ ⊆ ⋃ x : X, γ ⁻¹' U x := by
    intro t _
    exact mem_iUnion.mpr ⟨γ t, hxU (γ t)⟩
  obtain ⟨t, ht0, ht, ⟨m, hm⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun x ↦ (hU x).preimage hγ) hcover
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have htn : t n = 1 := hm n (Nat.le_succ m)
  choose c hc using hsub
  have hvertices (i : ℕ) : γ (t i) ∈ U (c i) ∧ γ (t (i + 1)) ∈ U (c i) :=
    ⟨hc i ⟨le_rfl, ht (Nat.le_succ i)⟩, hc i ⟨ht (Nat.le_succ i), le_rfl⟩⟩
  have hsum : (∑ i ∈ Finset.range n, edist (γ (t i)) (γ (t (i + 1)))) ≤
      eVariationOn γ univ := by
    simpa only [edist_comm] using eVariationOn.sum_le (f := γ) (n := n) ht (fun _ ↦ mem_univ _)
  have heps (ε : ℝ) (hε : 0 < ε) :
      edist (f a) (f b) ≤ (L : ℝ≥0∞) * (eVariationOn γ univ + ENNReal.ofReal ε) := by
    have hr : (∑ i ∈ Finset.range n, edist (γ (t i)) (γ (t (i + 1)))) <
        eVariationOn γ univ + ENNReal.ofReal ε :=
      hsum.trans_lt (ENNReal.lt_add_right htop (ENNReal.ofReal_pos.mpr hε).ne')
    obtain ⟨y, hy0, hyn, hyV, hycost⟩ := exists_dense_chain hS a b hn (fun i ↦ γ (t i))
      (by simpa only [ht0] using ha) (by simpa only [htn] using hb)
      (fun i ↦ U (c i)) (fun i ↦ hU (c i)) (fun i _ ↦ hvertices i) hr
    calc
      edist (f a) (f b) = edist (f (y 0)) (f (y n)) := by rw [hy0, hyn]
      _ ≤ ∑ i ∈ Finset.range n, edist (f (y i)) (f (y (i + 1))) :=
        edist_le_range_sum_edist (fun i ↦ f (y i)) n
      _ ≤ ∑ i ∈ Finset.range n, (L : ℝ≥0∞) * edist (y i : X) (y (i + 1) : X) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hbound (c i) _ _ (hyV i (Finset.mem_range.mp hi)).1
          (hyV i (Finset.mem_range.mp hi)).2
      _ = (L : ℝ≥0∞) * ∑ i ∈ Finset.range n, edist (y i : X) (y (i + 1) : X) :=
        (Finset.mul_sum ..).symm
      _ ≤ _ := by gcongr
  have hlim : Tendsto (fun ε : ℝ ↦ (L : ℝ≥0∞) *
      (eVariationOn γ univ + ENNReal.ofReal ε)) (𝓝[>] 0)
      (𝓝 ((L : ℝ≥0∞) * eVariationOn γ univ)) := by
    have hc : Continuous (fun ε : ℝ ↦ (L : ℝ≥0∞) *
        (eVariationOn γ univ + ENNReal.ofReal ε)) :=
      ENNReal.continuous_const_mul ENNReal.coe_ne_top |>.comp
        (continuous_const.add ENNReal.continuous_ofReal)
    simpa only [ENNReal.ofReal_zero, add_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall heps)

end EMetric

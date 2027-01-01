/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.ContinuousBounds
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max

/-! # Simultaneous continuous choices from locally uniform admissibility -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace TopologicalSpace
universe u

/-- Choose a continuous bound and a jointly continuous positive admissible cutoff. -/
theorem exists_continuous_admissible_bounds_of_locally_uniform
    {X : Type u} [MetricSpace X] (P : X → ℝ → ℝ → ℝ → Prop)
    (hmono : ∀ {x : X} {B B' «ω» «ω'» δ δ' : ℝ},
      B ≤ B' → «ω» ≤ «ω'» → δ' ≤ δ → P x B «ω» δ → P x B' «ω'» δ')
    (hlocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ B : ℝ, ∀ («ω» : ℝ), 0 < «ω» →
        ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ U, P y B «ω» δ)
    (c : ℝ) (hc : 0 < c) :
    ∃ C : C(X, ℝ), (∀ x, 1 < C x) ∧
      ∃ d : C(X × {«ω» : ℝ // 0 < «ω»}, ℝ),
        ∀ (x : X) («ω» : {r : ℝ // 0 < r}),
          d (x, «ω») ∈ Ioc (0 : ℝ) c ∧ P x (C x) «ω».1 (d (x, «ω»)) := by
  classical
  choose U hU hxU B hB using hlocal
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  let C : C(X, ℝ) := ⟨fun x => ∑ᶠ i, ρ i x • max 2 (B i),
    ρ.continuous_finsum_smul (fun _ _ _ => continuousAt_const)⟩
  have hC (x : X) : 1 < C x := by
    have htwo : (2 : ℝ) ≤ C x := by
      change 2 ≤ ∑ᶠ i, ρ i x • max 2 (B i)
      rw [← ρ.sum_finsupport_smul_eq_finsum (fun i _ => max 2 (B i))]
      simp only [smul_eq_mul]
      calc
        2 = ∑ i ∈ ρ.finsupport x, ρ i x * 2 := by
          rw [← Finset.sum_mul, ρ.sum_finsupport (mem_univ x), one_mul]
        _ ≤ ∑ i ∈ ρ.finsupport x, ρ i x * max 2 (B i) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (le_max_left _ _) (ρ.nonneg i x)
    exact (by norm_num : (1 : ℝ) < 2).trans_le htwo
  let q : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hq (k : ℕ) : 0 < q k := by dsimp only [q]; positivity
  choose d hd hP using fun (i : X) (k : ℕ) => hB i (q k) (hq k)
  let E : Finset X → ℕ → Finset ℝ := fun s N =>
    insert c ((s ×ˢ Finset.range (N + 1)).image (fun ik => d ik.1 ik.2))
  have hE (s : Finset X) (N : ℕ) : (E s N).Nonempty :=
    ⟨c, Finset.mem_insert_self _ _⟩
  have hEpos (s : Finset X) (N : ℕ) (a : ℝ) (ha : a ∈ E s N) : 0 < a := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hc
    · rcases Finset.mem_image.mp ha with ⟨⟨i, k⟩, _, rfl⟩
      exact hd i k
  have hEsub {s t : Finset X} {N M : ℕ} (hs : s ⊆ t) (hN : N ≤ M) :
      E s N ⊆ E t M := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_image.mp ha with ⟨⟨i, k⟩, hik, rfl⟩
      rcases Finset.mem_product.mp hik with ⟨hi, hk⟩
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨(i, k), Finset.mem_product.mpr
        ⟨hs hi, Finset.mem_range.mpr
          ((Finset.mem_range.mp hk).trans_le (Nat.add_le_add_right hN 1))⟩, rfl⟩
  let b : Finset X → ℕ → ℝ := fun s N => (E s N).min' (hE s N)
  have hbpos (s : Finset X) (N : ℕ) : 0 < b s N :=
    (Finset.lt_min'_iff _ _).mpr (hEpos s N)
  have hbc (s : Finset X) (N : ℕ) : b s N ≤ c :=
    Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hbd (s : Finset X) (N : ℕ) (i : X) (hi : i ∈ s) (k : ℕ) (hk : k ≤ N) :
      b s N ≤ d i k := by
    apply Finset.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, k),
      Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩, rfl⟩)
  have hbmono {s t : Finset X} {N M : ℕ} (hs : s ⊆ t) (hN : N ≤ M) :
      b t M ≤ b s N :=
    Finset.min'_le _ _ (hEsub hs hN (Finset.min'_mem _ _))
  let N : {r : ℝ // 0 < r} → ℕ := fun a => ⌈1 / a.1⌉₊
  let g : X × {r : ℝ // 0 < r} → ℝ := fun z => b (ρ.fintsupport z.1) (N z.2)
  have hglocal (z : X × {r : ℝ // 0 < r}) : ∃ A e : ℝ, 0 < e ∧
      ∀ᶠ y in 𝓝 z, (0 : ℝ) ≤ A ∧ e ≤ g y := by
    let M : ℕ := ⌈2 / z.2.1⌉₊
    refine ⟨0, b (ρ.fintsupport z.1) M, hbpos _ _, ?_⟩
    have hs : ∀ᶠ y : X × {r : ℝ // 0 < r} in 𝓝 z,
        ρ.fintsupport y.1 ⊆ ρ.fintsupport z.1 :=
      (continuous_fst.tendsto z).eventually (ρ.eventually_fintsupport_subset z.1)
    have hwc : Continuous (fun y : X × {r : ℝ // 0 < r} => y.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hw : ∀ᶠ y : X × {r : ℝ // 0 < r} in 𝓝 z, z.2.1 / 2 < y.2.1 :=
      (isOpen_lt continuous_const hwc).mem_nhds (by dsimp; linarith only [z.2.2])
    filter_upwards [hs, hw] with y hys hyw
    refine ⟨le_rfl, hbmono hys ?_⟩
    apply Nat.ceil_mono
    exact (div_le_div_iff₀ y.2.2 z.2.2).mpr (by linarith only [hyw])
  obtain ⟨_, dcont, hcont⟩ :=
    exists_continuous_pos_bounds_of_local_bounds (f := fun _ => (0 : ℝ)) (g := g) hglocal
  refine ⟨C, hC, dcont, ?_⟩
  intro x a
  have hdg : dcont (x, a) ≤ b (ρ.fintsupport x) (N a) := (hcont (x, a)).2.2.2
  refine ⟨⟨(hcont (x, a)).2.1, hdg.trans (hbc _ _)⟩, ?_⟩
  obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ x)
  have himem : i ∈ ρ.finsupport x := (ρ.mem_finsupport x).mpr hi.ne'
  let S : Finset ℝ := (ρ.finsupport x).image B
  have hS : S.Nonempty := ⟨B i, Finset.mem_image.mpr ⟨i, himem, rfl⟩⟩
  obtain ⟨j, hj, hjmin⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
  have hBj (i : X) (hi : i ∈ ρ.finsupport x) : B j ≤ B i :=
    hjmin.trans_le (Finset.min'_le S _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
  have hBjC : B j ≤ C x := by
    change B j ≤ ∑ᶠ i, ρ i x • max 2 (B i)
    rw [← ρ.sum_finsupport_smul_eq_finsum (fun i _ => max 2 (B i))]
    simp only [smul_eq_mul]
    calc
      B j = ∑ i ∈ ρ.finsupport x, ρ i x * B j := by
        rw [← Finset.sum_mul, ρ.sum_finsupport (mem_univ x), one_mul]
      _ ≤ ∑ i ∈ ρ.finsupport x, ρ i x * max 2 (B i) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          ((hBj i hi).trans (le_max_right _ _)) (ρ.nonneg i x)
  have hqa : q (N a) ≤ a.1 := by
    have hceil : 1 / a.1 ≤ (N a : ℝ) := Nat.le_ceil _
    have hm : 1 ≤ (N a : ℝ) * a.1 := (div_le_iff₀ a.2).mp hceil
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (N a : ℝ) + 1)).mpr
    simpa only [mul_comm] using hm.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)) a.2.le)
  have hu : x ∈ U j := hρ j (subset_closure ((ρ.mem_finsupport x).mp hj))
  exact hmono hBjC hqa (hdg.trans (hbd _ _ j
    (ρ.finsupport_subset_fintsupport x hj) (N a) le_rfl)) (hP j (N a) x hu)

end TopologicalSpace

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.UniformSpace.OfCompactT2
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max

/-!
# A positive extended modulus from continuous accuracy cutoffs

A locally finite family of real bumps counts the accuracy levels available at a
positive smallness parameter. Its reciprocal in the standard ENNReal topology
is continuous through infinity and vanishes locally uniformly as smallness tends
to zero. The input cutoff need not be monotone in accuracy.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ENNReal BigOperators
namespace TopologicalSpace
universe u

/-- Continuous positive accuracy cutoffs admit a positive extended modulus with locally
uniform decay, including its transition to infinity beyond the accuracy-one baseline. -/
theorem exists_continuous_positive_extended_modulus
    {X : Type u} [TopologicalSpace X]
    (d : C(X × {r : ℝ // 0 < r}, ℝ)) (hd : ∀ z, 0 < d z) :
    let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
    ∃ Ψ : C(X × {r : ℝ // 0 < r}, ℝ≥0∞),
      (∀ z, 0 < Ψ z) ∧
      TendstoLocallyUniformly
        (fun s : {r : ℝ // 0 < r} => fun x => Ψ (x, s)) (fun _ => 0)
        (Filter.comap (fun s : {r : ℝ // 0 < r} => s.1) (𝓝[>] (0 : ℝ))) ∧
      (∀ (x : X) (s : {r : ℝ // 0 < r}),
        d (x, ⟨1, zero_lt_one⟩) ≤ s.1 → Ψ (x, s) = ⊤) ∧
      ∀ (x : X) (s : {r : ℝ // 0 < r}) (a : ℝ≥0∞),
        (∀ «ω» : {r : ℝ // 0 < r}, s.1 ≤ d (x, «ω») →
          a ≤ ENNReal.ofReal «ω».1) → a ≤ Ψ (x, s) := by
  classical
  let : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
  let q : ℕ → {r : ℝ // 0 < r} := fun k =>
    ⟨1 / ((k : ℝ) + 1), one_div_pos.mpr (add_pos_of_nonneg_of_pos k.cast_nonneg zero_lt_one)⟩
  let c : ℕ → X → ℝ := fun k x => min (d (x, q k))
    (min (d (x, ⟨1, zero_lt_one⟩)) (q k).1)
  have hcpos (k : ℕ) (x : X) : 0 < c k x :=
    lt_min (hd _) (lt_min (hd _) (q k).2)
  have hcc (k : ℕ) : Continuous (c k) :=
    (d.continuous.comp (continuous_id.prodMk continuous_const)).min
      ((d.continuous.comp (continuous_id.prodMk continuous_const)).min continuous_const)
  have hcd (k : ℕ) (x : X) : c k x ≤ d (x, q k) := min_le_left _ _
  have hcbase (k : ℕ) (x : X) : c k x ≤ d (x, ⟨1, zero_lt_one⟩) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hcq (k : ℕ) (x : X) : c k x ≤ (q k).1 :=
    (min_le_right _ _).trans (min_le_right _ _)
  let b : ℕ → X × {r : ℝ // 0 < r} → ℝ :=
    fun k z => min 1 (max 0 (2 - 2 * z.2.1 / c k z.1))
  have hbc (k : ℕ) : Continuous (b k) := by
    exact continuous_const.min (continuous_const.max
      (continuous_const.sub ((continuous_const.mul
        (continuous_subtype_val.comp continuous_snd)).div
          ((hcc k).comp continuous_fst) (fun z => (hcpos k z.1).ne'))))
  have hb0 (k : ℕ) (z : X × {r : ℝ // 0 < r}) : 0 ≤ b k z :=
    le_min zero_le_one (le_max_left _ _)
  have hb1 (k : ℕ) (z : X × {r : ℝ // 0 < r}) : b k z ≤ 1 := min_le_left _ _
  have hbzero (k : ℕ) (z : X × {r : ℝ // 0 < r}) (hz : c k z.1 ≤ z.2.1) :
      b k z = 0 := by
    have ht : 2 ≤ 2 * z.2.1 / c k z.1 :=
      (le_div_iff₀ (hcpos k z.1)).mpr (by linarith)
    simp only [b, max_eq_left (sub_nonpos.mpr ht), min_eq_right zero_le_one]
  have hbactive (k : ℕ) (z : X × {r : ℝ // 0 < r}) (hz : b k z ≠ 0) :
      z.2.1 < c k z.1 := lt_of_not_ge fun h => hz (hbzero k z h)
  have hbone (k : ℕ) (z : X × {r : ℝ // 0 < r}) (hz : z.2.1 ≤ c k z.1 / 2) :
      b k z = 1 := by
    have ht : 2 * z.2.1 / c k z.1 ≤ 1 :=
      (div_le_iff₀ (hcpos k z.1)).mpr (by linarith)
    exact min_eq_left ((by linarith : (1 : ℝ) ≤ 2 - 2 * z.2.1 / c k z.1).trans
      (le_max_right _ _))
  have hlf : LocallyFinite fun k => Function.support (b k) := by
    intro z₀
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / z₀.2.1)
    refine ⟨{z | z₀.2.1 / 2 < z.2.1},
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).mem_nhds
        (half_lt_self z₀.2.2), ?_⟩
    apply (Set.finite_Iio N).subset
    intro k hk
    obtain ⟨z, hzk, hz⟩ := hk
    have hkpos : 0 < (k : ℝ) + 1 := add_pos_of_nonneg_of_pos k.cast_nonneg zero_lt_one
    have hsmall : z.2.1 < 1 / ((k : ℝ) + 1) :=
      (hbactive k z hzk).trans_le (hcq k z.1)
    have hmul := (lt_div_iff₀ hkpos).mp hsmall
    have hhalf : z₀.2.1 / 2 * ((k : ℝ) + 1) < 1 :=
      (mul_lt_mul_of_pos_right hz hkpos).trans hmul
    have hkbound : (k : ℝ) < 2 / z₀.2.1 :=
      (lt_div_iff₀ z₀.2.2).mpr (by nlinarith [z₀.2.2])
    exact_mod_cast hkbound.trans hN
  have hfinite (z : X × {r : ℝ // 0 < r}) :
      (Function.support fun k => b k z).Finite := hlf.point_finite z
  let A : X × {r : ℝ // 0 < r} → Finset ℕ := fun z => (hfinite z).toFinset
  have hAmem (z : X × {r : ℝ // 0 < r}) (k : ℕ) : k ∈ A z ↔ b k z ≠ 0 := by
    simp only [A, Set.Finite.mem_toFinset, Function.mem_support]
  let T : X × {r : ℝ // 0 < r} → ℝ := fun z => ∑ᶠ k, b k z
  have hTc : Continuous T := continuous_finsum hbc hlf
  have hsum (z : X × {r : ℝ // 0 < r}) : T z = ∑ k ∈ A z, b k z :=
    finsum_eq_sum_of_support_subset _ (fun k hk => (hAmem z k).mpr hk)
  let Ψ : C(X × {r : ℝ // 0 < r}, ℝ≥0∞) :=
    ⟨fun z => (ENNReal.ofReal (T z))⁻¹, (ENNReal.continuous_ofReal.comp hTc).inv⟩
  refine ⟨Ψ, fun z => ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top, ?_, ?_, ?_⟩
  · intro V hV x₀
    have hneigh : {r : ℝ≥0∞ | (0, r) ∈ V} ∈ 𝓝 (0 : ℝ≥0∞) :=
      UniformSpace.ball_mem_nhds _ hV
    obtain ⟨ε, hε, hsub⟩ := ENNReal.nhds_zero_basis.mem_iff.mp hneigh
    obtain ⟨N, hN, hNε⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (ENNReal.tendsto_inv_nat_nhds_zero.eventually (eventually_lt_nhds hε))).exists
    have hNr : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hN)
    let η : ℝ := (Finset.range N).inf' hNr (fun k => c k x₀ / 4)
    have hη : 0 < η := (Finset.lt_inf'_iff _).mpr
      (fun k _ => div_pos (hcpos k x₀) (by norm_num))
    have hηc (k : ℕ) (hk : k ∈ Finset.range N) : η ≤ c k x₀ / 4 :=
      Finset.inf'_le _ hk
    have hev : ∀ᶠ x in 𝓝 x₀, ∀ k ∈ Finset.range N, c k x₀ / 2 < c k x := by
      apply (eventually_all_finset (Finset.range N)).mpr
      intro k hk
      exact (hcc k).continuousAt.eventually (eventually_gt_nhds (half_lt_self (hcpos k x₀)))
    refine ⟨{x | ∀ k ∈ Finset.range N, c k x₀ / 2 < c k x}, hev, ?_⟩
    have hs : ∀ᶠ s : {r : ℝ // 0 < r} in
        Filter.comap (fun s : {r : ℝ // 0 < r} => s.1) (𝓝[>] (0 : ℝ)), s.1 < η :=
      (tendsto_comap.eventually ((eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds))
    filter_upwards [hs] with s hs x hx
    have hfirst (k : ℕ) (hk : k ∈ Finset.range N) : b k (x, s) = 1 :=
      hbone k (x, s) (by have := hηc k hk; have := hx k hk; linarith)
    have hsubset : Finset.range N ⊆ A (x, s) := by
      intro k hk
      exact (hAmem (x, s) k).mpr (by rw [hfirst k hk]; exact one_ne_zero)
    have hNT : (N : ℝ) ≤ T (x, s) := by
      rw [hsum]
      calc
        (N : ℝ) = ∑ k ∈ Finset.range N, b k (x, s) := by
          rw [Finset.sum_congr rfl hfirst]
          simp
        _ ≤ ∑ k ∈ A (x, s), b k (x, s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun k _ _ => hb0 k (x, s))
    have hPsi : Ψ (x, s) ≤ (N : ℝ≥0∞)⁻¹ := by
      change (ENNReal.ofReal (T (x, s)))⁻¹ ≤ _
      apply ENNReal.inv_le_inv'
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hNT
    exact hsub (hPsi.trans_lt hNε)
  · intro x s hs
    have hz : T (x, s) = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero
      intro k
      exact hbzero k (x, s) ((hcbase k x).trans hs)
    change (ENNReal.ofReal (T (x, s)))⁻¹ = ⊤
    rw [hz, ENNReal.ofReal_zero, ENNReal.inv_zero]
  · intro x s a ha
    by_cases hA : (A (x, s)).Nonempty
    · let m := (A (x, s)).max' hA
      have hm : m ∈ A (x, s) := Finset.max'_mem _ _
      have hs : s.1 ≤ d (x, q m) :=
        (hbactive m (x, s) ((hAmem (x, s) m).mp hm)).le.trans (hcd m x)
      have hAc : (A (x, s)).card ≤ m + 1 := by
        apply (Finset.card_le_card ?_).trans_eq (Finset.card_range (m + 1))
        intro k hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ _ hk))
      have hTbound : T (x, s) ≤ (m : ℝ) + 1 := by
        rw [hsum]
        calc
          (∑ k ∈ A (x, s), b k (x, s)) ≤ ∑ _k ∈ A (x, s), (1 : ℝ) :=
            Finset.sum_le_sum (fun k _ => hb1 k (x, s))
          _ = ((A (x, s)).card : ℝ) := by simp
          _ ≤ (m : ℝ) + 1 := by exact_mod_cast hAc
      apply (ha (q m) hs).trans
      change ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ (ENNReal.ofReal (T (x, s)))⁻¹
      rw [one_div, ENNReal.ofReal_inv_of_pos
        (add_pos_of_nonneg_of_pos m.cast_nonneg zero_lt_one)]
      exact ENNReal.inv_le_inv' (ENNReal.ofReal_le_ofReal hTbound)
    · have hz : T (x, s) = 0 := by rw [hsum, Finset.not_nonempty_iff_eq_empty.mp hA]; simp
      change a ≤ (ENNReal.ofReal (T (x, s)))⁻¹
      rw [hz, ENNReal.ofReal_zero, ENNReal.inv_zero]
      exact le_top

end TopologicalSpace

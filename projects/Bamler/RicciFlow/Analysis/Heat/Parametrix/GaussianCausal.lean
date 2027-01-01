/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.GaussianJets
import RicciFlow.Analysis.Calculus.ZeroExtension

/-!
# Compact Gaussian estimates and causal finite regularity

Actual Cq phase and amplitude functions produce uniform full-tensor bounds on
compact cores and causal Cq regularity when the time power exceeds q. The
actual exterior and boundary jets vanish. Local finite-jet continuity supplies
the needed input bounds; no finite-dimensionality or completeness is assumed.
The phase is required to be nonnegative only on the positive-time side.

These results assemble generic scalar analysis. Geometric phase production,
transport coefficients and arbitrary-power annular absorption remain separate.
The domain universe is unrestricted; the zero-extension theorem transports
its internal derivative induction through linear isometries.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter HeatParametrix
open scoped Topology ContDiff

namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_local_input_jet_bound {U : Set (E × ℝ)} (hU : IsOpen U)
    {q : ℕ} {f : E × ℝ → ℝ} (hf : ContDiffOn ℝ q f U) {x : E × ℝ} (hx : x ∈ U) :
    ∃ M ≥ 0, ∃ V : Set (E × ℝ), IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, ∀ k : ℕ, k ≤ q → ‖iteratedFDeriv ℝ k f y‖ ≤ M := by
  have hb : ∀ᶠ y in 𝓝 x, ∀ k ∈ Finset.range (q + 1),
      ‖iteratedFDeriv ℝ k f y‖ ≤ ‖iteratedFDeriv ℝ k f x‖ + 1 := by
    apply (eventually_all_finset _).2
    intro k hk
    have hkq : k ≤ q := by have := Finset.mem_range.mp hk; omega
    have hc := (hf.contDiffAt (hU.mem_nhds hx)).continuousAt_iteratedFDeriv
      (show (k : ℕ∞ω) ≤ q by exact_mod_cast hkq)
    exact (hc.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ hy => hy.le)
  obtain ⟨V, hVb, hV, hxV⟩ := eventually_nhds_iff.mp hb
  let M := ∑ k ∈ Finset.range (q + 1), (‖iteratedFDeriv ℝ k f x‖ + 1)
  refine ⟨M, Finset.sum_nonneg (fun k _ => by positivity), V, hV, hxV, ?_⟩
  intro y hy k hk
  have hkr : k ∈ Finset.range (q + 1) := by simp; omega
  exact (hVb y hy k hkr).trans
    (Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j f x‖ + 1)
      (fun j (_ : j ∈ Finset.range (q + 1)) => by positivity) hkr)

private theorem exists_compact_input_jet_bound {U K : Set (E × ℝ)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {q : ℕ} {f : E × ℝ → ℝ}
    (hf : ContDiffOn ℝ q f U) :
    ∃ M ≥ 0, ∃ V : Set (E × ℝ), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∀ y ∈ V, ∀ k : ℕ, k ≤ q → ‖iteratedFDeriv ℝ k f y‖ ≤ M := by
  have hb (k : Fin (q + 1)) : ∃ C, ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ C :=
    hK.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hf hU
        (by exact_mod_cast (show k.val ≤ q by omega))).mono hKU)
  choose C hC using hb
  let M := ∑ k : Fin (q + 1), (max 0 (C k) + 1)
  let V := ⋂ k : Fin (q + 1), U ∩ {y | ‖iteratedFDeriv ℝ k f y‖ < max 0 (C k) + 1}
  have hV : IsOpen V := isOpen_iInter_of_finite (fun k =>
    (ContinuousOn.continuousOn_iteratedFDeriv hf hU
      (by exact_mod_cast (show k.val ≤ q by omega))).norm.isOpen_inter_preimage hU isOpen_Iio)
  have hKV : K ⊆ V := by
    intro x hx
    simp only [V, mem_iInter, mem_inter_iff, mem_ofPred_eq]
    exact fun k =>
      ⟨hKU hx, (hC k x hx).trans_lt (by have := le_max_right 0 (C k); linarith)⟩
  have hVU : V ⊆ U := fun y hy =>
    (mem_iInter.mp hy (⟨0, by omega⟩ : Fin (q + 1))).1
  refine ⟨M, Finset.sum_nonneg (fun k _ => by positivity), V, hV, hKV, hVU, ?_⟩
  intro y hy k hk
  let i : Fin (q + 1) := ⟨k, by omega⟩
  have hi : ‖iteratedFDeriv ℝ k f y‖ ≤ max 0 (C i) + 1 :=
    le_of_lt (show ‖iteratedFDeriv ℝ k f y‖ < max 0 (C i) + 1 from (mem_iInter.mp hy i).2)
  exact hi.trans (Finset.single_le_sum (f := fun j => max 0 (C j) + 1)
    (fun j (_ : j ∈ Finset.univ) => by positivity) (Finset.mem_univ i))

/-- A single Gaussian tensor bound on a compact core, with input bounds produced internally. -/
theorem exists_gaussian_jet_bound_on_compact {U K : Set (E × ℝ)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {q : ℕ} {S A : E × ℝ → ℝ}
    (hS : ContDiffOn ℝ q S U) (hA : ContDiffOn ℝ q A U)
    (hS0 : ∀ y ∈ U, 0 < y.2 → 0 ≤ S y) (a : ℝ) :
    ∃ C ≥ 0, ∀ x ∈ K, 0 < x.2 → x.2 ≤ 1 → ∀ n : ℕ, n ≤ q →
      ‖iteratedFDeriv ℝ n (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z) x‖ ≤
        C * x.2 ^ (a - n) * Real.exp (-(S x / x.2) / 2) := by
  obtain ⟨MS, hMS, VS, hVS, hKS, hSU, hbS⟩ := exists_compact_input_jet_bound hU hK hKU hS
  obtain ⟨MA, hMA, VA, hVA, hKA, _, hbA⟩ := exists_compact_input_jet_bound hU hK hKU hA
  let V := (VS ∩ VA) ∩ {z : E × ℝ | 0 < z.2}
  have hV : IsOpen V := (hVS.inter hVA).inter (isOpen_lt continuous_const continuous_snd)
  have hVU : V ⊆ U := fun _ hy => hSU hy.1.1
  obtain ⟨C, hC, hc⟩ := exists_gaussian_jet_bound hV (hS.mono hVU) (hA.mono hVU)
    (fun _ hy => hy.2) (fun y hy => hS0 y (hVU hy) hy.2) a
    (M := max MS MA) (le_trans hMS (le_max_left _ _))
    (fun y hy j _ hj => (hbS y hy.1.1 j hj).trans (le_max_left _ _))
    (fun y hy j hj => (hbA y hy.1.2 j hj).trans (le_max_right _ _))
  exact ⟨C, hC, fun x hx ht h1 n hn => hc x ⟨⟨hKS hx, hKA hx⟩, ht⟩ h1 n hn⟩

private theorem gaussian_contDiff_positive {U : Set (E × ℝ)} {q : ℕ}
    {S A : E × ℝ → ℝ} (hS : ContDiffOn ℝ q S U) (hA : ContDiffOn ℝ q A U) (a : ℝ) :
    ContDiffOn ℝ q (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z)
      (U ∩ {z | 0 < z.2}) := by
  apply ContDiffOn.mul
  · apply ContDiffOn.mul
    · exact contDiffOn_snd.rpow_const_of_ne (fun _ hz => ne_of_gt hz.2)
    · apply ContDiffOn.exp
      exact (hS.mono inter_subset_left).neg.div contDiffOn_snd
        (fun _ hz => ne_of_gt hz.2)
  · exact hA.mono inter_subset_left

private theorem gaussian_input_decay {U : Set (E × ℝ)} (hU : IsOpen U) {q : ℕ}
    {S A : E × ℝ → ℝ} (hS : ContDiffOn ℝ q S U) (hA : ContDiffOn ℝ q A U)
    (hS0 : ∀ y ∈ U, 0 < y.2 → 0 ≤ S y) {a : ℝ} (ha : (q : ℝ) < a)
    {x : E × ℝ} (hxU : x ∈ U) (hx : x ∉ {z : E × ℝ | 0 < z.2})
    {k : ℕ} (hk : k ≤ q) : ∃ C ≥ 0, ∀ᶠ y in 𝓝 x, y ∈ U ∩ {z | 0 < z.2} →
      ‖iteratedFDeriv ℝ k (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z) y‖ ≤
        C * ‖y - x‖ ^ (a - k) := by
  obtain ⟨MS, hMS, VS, hVS, hxVS, hbS⟩ := exists_local_input_jet_bound hU hS hxU
  obtain ⟨MA, hMA, VA, hVA, hxVA, hbA⟩ := exists_local_input_jet_bound hU hA hxU
  let V := (U ∩ VS ∩ VA ∩ {z : E × ℝ | z.2 < 1}) ∩ {z | 0 < z.2}
  have hV : IsOpen V := (((hU.inter hVS).inter hVA).inter
    (isOpen_lt continuous_snd continuous_const)).inter (isOpen_lt continuous_const continuous_snd)
  have hVU : V ⊆ U := fun _ hy => hy.1.1.1.1
  obtain ⟨C, hC, hc⟩ := exists_gaussian_jet_bound hV (hS.mono hVU) (hA.mono hVU)
    (fun _ hy => hy.2) (fun y hy => hS0 y (hVU hy) hy.2) a
    (M := max MS MA) (le_trans hMS (le_max_left _ _))
    (fun y hy j _ hj => (hbS y hy.1.1.1.2 j hj).trans (le_max_left _ _))
    (fun y hy j hj => (hbA y hy.1.1.2 j hj).trans (le_max_right _ _))
  refine ⟨C, hC, ?_⟩
  have hx0 : x.2 ≤ 0 := le_of_not_gt hx
  have ht : {z : E × ℝ | z.2 < 1} ∈ 𝓝 x :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds (by change x.2 < 1; linarith)
  filter_upwards [hVS.mem_nhds hxVS, hVA.mem_nhds hxVA, ht] with y hyS hyA hyt
  intro hy
  have hyV : y ∈ V := ⟨⟨⟨⟨hy.1, hyS⟩, hyA⟩, hyt⟩, hy.2⟩
  have hy0 : 0 < y.2 := hy.2
  have hd : y.2 ≤ ‖y - x‖ :=
    (le_trans (by linarith) (le_abs_self (y.2 - x.2))).trans (norm_snd_le (y - x))
  have he : Real.exp (-(S y / y.2) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have hh := div_nonneg (hS0 y hy.1 hy.2) hy0.le
      linarith)
  calc
    ‖iteratedFDeriv ℝ k (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z) y‖
      ≤ C * y.2 ^ (a - k) * Real.exp (-(S y / y.2) / 2) := hc y hyV hyt.le k hk
    _ ≤ C * y.2 ^ (a - k) :=
      mul_le_of_le_one_right (mul_nonneg hC (Real.rpow_nonneg hy0.le _)) he
    _ ≤ C * ‖y - x‖ ^ (a - k) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0.le hd (by
        have hkR : (k : ℝ) ≤ q := by exact_mod_cast hk
        linarith)) hC

/-- Local causal Gaussian regularity from actual Cq inputs; no compactness is needed. -/
theorem contDiffOn_causal_gaussian {U : Set (E × ℝ)} (hU : IsOpen U) {q : ℕ}
    {S A : E × ℝ → ℝ} (hS : ContDiffOn ℝ q S U) (hA : ContDiffOn ℝ q A U)
    (hS0 : ∀ y ∈ U, 0 < y.2 → 0 ≤ S y) {a : ℝ} (ha : (q : ℝ) < a) :
    ContDiffOn ℝ q ({z : E × ℝ | 0 < z.2}.indicator
      (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z)) U :=
  DifferentialGeometry.Analysis.contDiffOn_indicator_of_jet_decay hU
    (isOpen_lt continuous_const continuous_snd) (gaussian_contDiff_positive hS hA a) ha
    (fun _ hxU hx _ hk => gaussian_input_decay hU hS hA hS0 ha hxU hx hk)

/-- All actual causal Gaussian jets through q vanish on the nonpositive-time side. -/
theorem iteratedFDeriv_causal_gaussian_eq_zero {U : Set (E × ℝ)} (hU : IsOpen U) {q : ℕ}
    {S A : E × ℝ → ℝ} (hS : ContDiffOn ℝ q S U) (hA : ContDiffOn ℝ q A U)
    (hS0 : ∀ y ∈ U, 0 < y.2 → 0 ≤ S y) {a : ℝ} (ha : (q : ℝ) < a)
    {x : E × ℝ} (hx : x ∈ U) (ht : x.2 ≤ 0) {k : ℕ} (hk : k ≤ q) :
    iteratedFDeriv ℝ k ({z : E × ℝ | 0 < z.2}.indicator
      (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z)) x = 0 :=
  DifferentialGeometry.Analysis.iteratedFDeriv_indicator_eq_zero_of_jet_decay hU
    (isOpen_lt continuous_const continuous_snd) (gaussian_contDiff_positive hS hA a) ha
    (fun _ hxU hx _ hk => gaussian_input_decay hU hS hA hS0 ha hxU hx hk)
    hx (not_lt.mpr ht) hk

end HeatParametrix

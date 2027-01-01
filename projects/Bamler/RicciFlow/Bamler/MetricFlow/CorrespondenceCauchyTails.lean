/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ComparisonReindex
import RicciFlow.Bamler.MetricFlow.CorrespondenceTriangle
import RicciFlow.Bamler.MetricFlow.CorrespondenceSymmetry
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
/-! # Actual consecutive comparisons and their exceptional tails
The first stage of journal Lemma 5.19. All comparisons contain actual couplings;
within-correspondence self-distance is not assumed to vanish on partial domains.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A J : Set ℝ}

/-- A within-correspondence Cauchy family has an actual strictly increasing subsequence
with consecutive comparisons at any prescribed positive radii. -/
theorem exists_subsequence_comparisons_of_cauchy
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      C.fDistanceWithin i j (μ i) (μ j) J ≤ ENNReal.ofReal ε)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (∀ n,
      (C.reindex φ).AdmissibleComparison n (n + 1) (μ (φ n)) (μ (φ (n + 1))) J (r n)) := by
  classical
  choose N hN using fun n => hc (r n / 2) (half_pos (hr n))
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun n m => max (N (n + 1)) (m + 1))
  have hφ : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro n
    change φ n < max (N (n + 1)) (φ n + 1)
    exact (Nat.lt_succ_self (φ n)).trans_le (le_max_right _ _)
  have hNφ (n : ℕ) : N n ≤ φ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  have hex (n : ℕ) : Nonempty
      ((C.reindex φ).AdmissibleComparison n (n + 1) (μ (φ n)) (μ (φ (n + 1))) J (r n)) := by
    have hd : C.fDistanceWithin (φ n) (φ (n + 1)) (μ (φ n)) (μ (φ (n + 1))) J <
        ENNReal.ofReal (r n) :=
      (hN n (φ n) (hNφ n) (φ (n + 1))
        ((hNφ n).trans (hφ.monotone (Nat.le_succ n)))).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff (hr n)).mpr (by linarith [hr n]))
    obtain ⟨a, ⟨B⟩, ha⟩ := fDistanceWithin_lt_iff.mp hd
    have har : a ≤ r n := ((ENNReal.ofReal_lt_ofReal_iff (hr n)).mp ha).le
    exact ⟨(B.monoRadius har).reindex φ⟩
  exact ⟨φ, hφ, ⟨fun n => Classical.choice (hex n)⟩⟩

/-- Summable squared radii give a null limsup of the ACTUAL consecutive exceptional
sets. Every designated time survives, and every surviving time is eventually good. -/
theorem exists_null_exceptional_of_summable_successive_comparisons
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    {r : ℕ → ℝ}
    (B : ∀ n, C.AdmissibleComparison n (n + 1) (μ n) (μ (n + 1)) J (r n))
    (hr : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞) :
    ∃ E : Set ℝ, E ⊆ A ∧ volume E = 0 ∧ J ⊆ A \ E ∧
      ∀ t ∈ A \ E, ∀ᶠ n in atTop, t ∈ A \ (B n).exceptional := by
  let E := limsup (fun n => (B n).exceptional) atTop
  have hsum : (∑' n, volume (B n).exceptional) ≠ ∞ :=
    ne_top_of_le_ne_top hr (ENNReal.tsum_le_tsum fun n => (B n).volume_le)
  have hnull : volume E = 0 := measure_limsup_atTop_eq_zero hsum
  refine ⟨E, ?_, hnull, ?_, ?_⟩
  · intro t ht
    obtain ⟨n, hn⟩ := ((mem_limsup_iff_frequently_mem).mp ht).exists
    exact (B n).exceptional_subset hn
  · intro t ht
    refine ⟨((B 0).retained ht).1, ?_⟩
    intro hE
    obtain ⟨n, hn⟩ := ((mem_limsup_iff_frequently_mem).mp hE).exists
    exact ((B n).retained ht).2 hn
  · intro t ht
    have hn : ∀ᶠ n in atTop, t ∉ (B n).exceptional :=
      not_frequently.mp (fun hf => ht.2 ((mem_limsup_iff_frequently_mem).mpr hf))
    exact hn.mono fun _ hn => ⟨ht.1, hn⟩

private def comparisonOnTail
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    {r : ℕ → ℝ}
    (B : ∀ n, C.AdmissibleComparison n (n + 1) (μ n) (μ (n + 1)) J (r n))
    {N k : ℕ} (hNk : N ≤ k) :
    C.AdmissibleComparison k (k + 1) (μ k) (μ (k + 1))
      (A \ ⋃ n ≥ N, (B n).exceptional) (r k) :=
  ⟨(B k).positive, (B k).exceptional, (B k).measurable_exceptional,
    (B k).exceptional_subset, (fun _ ht =>
      ⟨ht.1, fun hk => ht.2 (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hNk, hk⟩⟩)⟩),
    (B k).defined, (B k).coupling, (B k).isCoupling, (B k).volume_le, (B k).kernel_cost_le⟩

private theorem distance_tail_partial_sum
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    {r : ℕ → ℝ}
    (B : ∀ n, C.AdmissibleComparison n (n + 1) (μ n) (μ (n + 1)) J (r n))
    {N m n : ℕ} (hNm : N ≤ m) (hmn : m ≤ n) :
    C.fDistanceWithin m n (μ m) (μ n) (A \ ⋃ k ≥ N, (B k).exceptional) ≤
      2 * ENNReal.ofReal (r m) + ∑ k ∈ Finset.Ico m n, ENNReal.ofReal (r k) := by
  induction n, hmn using Nat.le_induction with
  | base =>
      let D := comparisonOnTail C μ B hNm
      have h := fDistanceWithin_le_of_comparison (D.comp D.symm)
      simpa only [Finset.Ico_self, Finset.sum_empty, add_zero,
        ENNReal.ofReal_add (B m).positive.le (B m).positive.le, two_mul] using h
  | succ n hmn ih =>
      have hstep := fDistanceWithin_le_of_comparison
        (comparisonOnTail C μ B (hNm.trans hmn))
      calc
        _ ≤ C.fDistanceWithin m n (μ m) (μ n) (A \ ⋃ k ≥ N, (B k).exceptional) +
            C.fDistanceWithin n (n + 1) (μ n) (μ (n + 1))
              (A \ ⋃ k ≥ N, (B k).exceptional) := C.fDistanceWithin_triangle
        _ ≤ (2 * ENNReal.ofReal (r m) + ∑ k ∈ Finset.Ico m n, ENNReal.ofReal (r k)) +
            ENNReal.ofReal (r n) := add_le_add ih hstep
        _ = _ := by rw [Finset.sum_Ico_succ_top hmn, add_assoc]

/-- On a common good tail, all later indices have within-distance at most three
times the radius tail sum. This includes the diagonal with partial embedding domains. -/
theorem fDistanceWithin_tail_le_tsum
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    {r : ℕ → ℝ}
    (B : ∀ n, C.AdmissibleComparison n (n + 1) (μ n) (μ (n + 1)) J (r n))
    {N m n : ℕ} (hNm : N ≤ m) (hNn : N ≤ n) :
    C.fDistanceWithin m n (μ m) (μ n) (A \ ⋃ k ≥ N, (B k).exceptional) ≤
      3 * ∑' k, if N ≤ k then ENNReal.ofReal (r k) else 0 := by
  have hord (a b : ℕ) (hNa : N ≤ a) (hab : a ≤ b) :
      C.fDistanceWithin a b (μ a) (μ b) (A \ ⋃ k ≥ N, (B k).exceptional) ≤
        3 * ∑' k, if N ≤ k then ENNReal.ofReal (r k) else 0 := by
    let R := ∑' k, if N ≤ k then ENNReal.ofReal (r k) else 0
    have hsingle : ENNReal.ofReal (r a) ≤ R := by
      have hh := ENNReal.le_tsum (f := fun k => if N ≤ k then ENNReal.ofReal (r k) else 0) a
      simpa only [ite_eq_left hNa] using hh
    have hsum : (∑ k ∈ Finset.Ico a b, ENNReal.ofReal (r k)) ≤ R := by
      calc
        _ = ∑ k ∈ Finset.Ico a b, (if N ≤ k then ENNReal.ofReal (r k) else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [ite_eq_left (hNa.trans (Finset.mem_Ico.mp hk).1)]
        _ ≤ _ := ENNReal.sum_le_tsum _
    exact (distance_tail_partial_sum C μ B hNa hab).trans
      ((add_le_add (mul_le_mul' le_rfl hsingle) hsum).trans_eq (by dsimp [R]; ring))
  rcases le_total m n with hmn | hnm
  · exact hord m n hNm hmn
  · rw [C.fDistanceWithin_comm]
    exact hord n m hNn hnm

private theorem tailSum_eq (f : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑' k, if N ≤ k then f k else 0) = ∑' k, f (k + N) := by
  have hi : Function.Injective (fun k : ℕ => k + N) := fun _ _ h => Nat.add_right_cancel h
  have h := hi.tsum_eq (f := fun k => if N ≤ k then f k else 0) (by
    intro k hk
    have hNk : N ≤ k := by
      by_contra hn
      simp only [Function.mem_support, ite_eq_right hn, ne_eq, not_true_eq_false] at hk
    exact ⟨k - N, Nat.sub_add_cancel hNk⟩)
  simpa only [ite_eq_left (Nat.le_add_left N _)] using h.symm

/-- The volume of the actual consecutive exceptional-set tail is bounded by the
corresponding squared-radius tail sum. -/
theorem volume_tail_exceptional_le
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    {r : ℕ → ℝ}
    (B : ∀ n, C.AdmissibleComparison n (n + 1) (μ n) (μ (n + 1)) J (r n)) (N : ℕ) :
    volume (⋃ k ≥ N, (B k).exceptional) ≤ ∑' k, ENNReal.ofReal (r (k + N) ^ 2) := by
  rw [← tailSum_eq (fun k => ENNReal.ofReal (r k ^ 2)) N]
  have hset : (⋃ k ≥ N, (B k).exceptional) =
      ⋃ k, if N ≤ k then (B k).exceptional else ∅ := by
    ext t
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, hk, ht⟩
      exact ⟨k, by simpa only [ite_eq_left hk] using ht⟩
    · rintro ⟨k, ht⟩
      by_cases hk : N ≤ k
      · exact ⟨k, hk, by simpa only [ite_eq_left hk] using ht⟩
      · simp only [ite_eq_right hk, notMem_empty] at ht
  rw [hset]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => ?_)
  by_cases hk : N ≤ k
  · simpa only [ite_eq_left hk] using (B k).volume_le
  · simp only [ite_eq_right hk, measure_empty, le_refl]

/-- Summable squared radii force the volumes of the actual exceptional tails to zero. -/
theorem tendsto_volume_tail_exceptional_zero
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    {r : ℕ → ℝ}
    (B : ∀ n, C.AdmissibleComparison n (n + 1) (μ n) (μ (n + 1)) J (r n))
    (hr : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞) :
    Tendsto (fun N => volume (⋃ k ≥ N, (B k).exceptional)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_sum_nat_add _ hr) (fun _ => bot_le)
    (C.volume_tail_exceptional_le μ B)

/-- Summable radii give uniform Cauchy control retaining each entire good-time tail. -/
theorem eventually_fDistanceWithin_tail_lt
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    {r : ℕ → ℝ}
    (B : ∀ n, C.AdmissibleComparison n (n + 1) (μ n) (μ (n + 1)) J (r n))
    (hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ m ≥ N, ∀ n ≥ N,
      C.fDistanceWithin m n (μ m) (μ n) (A \ ⋃ k ≥ N, (B k).exceptional) < ε := by
  have hlim : Tendsto (fun N => 3 * ∑' k, ENNReal.ofReal (r (k + N))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := (3 : ℝ≥0∞))
      (ENNReal.tendsto_sum_nat_add _ hr) (Or.inr (by norm_num))
  filter_upwards [hlim.eventually_lt_const hε] with N hN m hm n hn
  have hh := C.fDistanceWithin_tail_le_tsum μ B hm hn
  rw [tailSum_eq] at hh
  exact hh.trans_lt hN


/-- Any fixed set contained in one good-time tail is retained by the resulting
within-correspondence Cauchy estimates. -/
theorem fDistanceWithin_cauchy_of_good_tail
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    {r : ℕ → ℝ}
    (B : ∀ n, C.AdmissibleComparison n (n + 1) (μ n) (μ (n + 1)) J (r n))
    (hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞)
    {K : Set ℝ} (hK : ∃ N, K ⊆ A \ ⋃ k ≥ N, (B k).exceptional) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      C.fDistanceWithin m n (μ m) (μ n) K ≤ ENNReal.ofReal ε := by
  obtain ⟨M, hM⟩ := hK
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (C.eventually_fDistanceWithin_tail_lt μ B hr (ENNReal.ofReal_pos.mpr hε))
  refine ⟨max M N, fun m hm n hn => ?_⟩
  have hsub : K ⊆ A \ ⋃ k ≥ max M N, (B k).exceptional := by
    intro t ht
    refine ⟨(hM ht).1, ?_⟩
    intro hbad
    obtain ⟨k, hk⟩ := mem_iUnion.mp hbad
    obtain ⟨hkN, htk⟩ := mem_iUnion.mp hk
    exact (hM ht).2 (mem_iUnion.mpr ⟨k,
      mem_iUnion.mpr ⟨(le_max_left M N).trans hkN, htk⟩⟩)
  exact (fDistanceWithin_mono_retained hsub).trans
    (hN (max M N) (le_max_right M N) m hm n hn).le
end Bamler.MetricFlow.Correspondence

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceIncreasingConvergence
import RicciFlow.Bamler.MetricFlow.PairCauchyLimit
import RicciFlow.Bamler.MetricFlow.PairConvergenceRealization
/-! # Intrinsic Cauchy limits for countably many increasing retained sets -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow.Correspondence
universe u
variable {A : Set ℝ} (P : ℕ → MetricFlowPair.{u} A)
/-- A sequence intrinsically Cauchy for every set J_k admits a strict
subsequence and ACTUAL adjacent comparisons retaining J_n at the n-th step,
at any prescribed positive radii. Monotonicity is unnecessary for this extraction. -/
theorem exists_subsequence_comparisons_of_increasing_cauchy
    (J : ℕ → Set ℝ)
    (hc : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      fDistance (P i) (P j) (J k) ≤ ENNReal.ofReal ε)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ C : ∀ n, BinaryCorrespondence.{u, u} (P (φ n)) (P (φ (n + 1))),
        Nonempty (∀ n, (C n).AdmissibleComparison false true
          (P (φ n)).conjugate (P (φ (n + 1))).conjugate (J n) (r n)) := by
  classical
  choose N hN using fun n => hc n (r n / 2) (half_pos (hr n))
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
  have hex (n : ℕ) : ∃ C : BinaryCorrespondence.{u, u} (P (φ n)) (P (φ (n + 1))),
      Nonempty (C.AdmissibleComparison false true
        (P (φ n)).conjugate (P (φ (n + 1))).conjugate (J n) (r n)) := by
    have hd : fDistance (P (φ n)) (P (φ (n + 1))) (J n) < ENNReal.ofReal (r n) :=
      (hN n (φ n) (hNφ n) (φ (n + 1))
        ((hNφ n).trans (hφ.monotone (Nat.le_succ n)))).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff (hr n)).mpr (by linarith [hr n]))
    obtain ⟨C, a, ⟨B⟩, ha⟩ := (fDistance_lt_iff_comparison _ _ (J n)).mp hd
    have har : a ≤ r n := ((ENNReal.ofReal_lt_ofReal_iff (hr n)).mp ha).le
    exact ⟨C, ⟨B.monoRadius har⟩⟩
  choose C hC using hex
  exact ⟨φ, hφ, C, ⟨fun n => Classical.choice (hC n)⟩⟩
end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair
open MetricFlow.Correspondence
universe u v
variable {A : Set ℝ} (P : ℕ → MetricFlowPair.{u} A)
/-- Place all actual adjacent comparisons, with possibly different retained
sets, in ONE complete separable source-universe correspondence. Every radius,
exceptional set and original coupling measure is preserved EXACTLY. -/
theorem exists_complete_correspondence_of_adjacent_comparisons_varying_retained
    (J : ℕ → Set ℝ)
    (C : ∀ n, BinaryCorrespondence.{u, v} (P n) (P (n + 1))) {r : ℕ → ℝ}
    (B : ∀ n, (C n).AdmissibleComparison false true (P n).conjugate
      (P (n + 1)).conjugate (J n) (r n)) :
    ∃ D : MetricFlow.Correspondence.{u, u} (fun n => (P n).flow) A,
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      ∃ B' : ∀ n, D.AdmissibleComparison n (n + 1) (P n).conjugate
          (P (n + 1)).conjugate (J n) (r n),
        ∃ hE : ∀ n, (B' n).exceptional = (B n).exceptional,
          ∀ n (t : (A \ (B n).exceptional : Set ℝ)),
            (B' n).coupling ⟨t, by simpa only [hE n] using t.property⟩ = (B n).coupling t := by
  let B₀ (n : ℕ) := (B n).monoRetained (empty_subset (J n))
  obtain ⟨D,hc,hs,B₁,hE,hq⟩ := exists_complete_correspondence_of_adjacent_comparisons P C B₀
  have hE' (n : ℕ) : (B₁ n).exceptional = (B n).exceptional := hE n
  have hret (n : ℕ) : J n ⊆ A \ (B₁ n).exceptional := by
    intro t ht
    have hh := (B n).retained ht
    exact ⟨hh.1,fun he => hh.2 (by simpa only [hE' n] using he)⟩
  let B₂ (n : ℕ) := (B₁ n).retainGoodTimes (hret n)
  exact ⟨D,hc,hs,B₂,hE',hq⟩
end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair
open MetricFlow.Correspondence
universe u v
variable {A : Set ℝ} (P : ℕ → MetricFlowPair.{u} A)
/-- Actual summable adjacent comparisons retaining increasing sets construct
ONE actual pair defined on their entire union, with intrinsic convergence
of the whole sequence for every retained stage. -/
theorem exists_limit_of_increasing_summable_adjacent_comparisons
    (J : ℕ → Set ℝ) (hJ : Monotone J)
    (C : ∀ n, BinaryCorrespondence.{u, v} (P n) (P (n + 1))) {r : ℕ → ℝ}
    (B : ∀ n, (C n).AdmissibleComparison false true (P n).conjugate
      (P (n + 1)).conjugate (J n) (r n))
    (hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞)
    (hr2 : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞) :
    ∃ Q : MetricFlowPair.{u} A, Q.IsFullyDefinedOn (⋃ k, J k) ∧
      ∀ k, Tendsto (fun n => fDistance (P n) Q (J k)) atTop (𝓝 0) := by
  obtain ⟨D,hc,hs,B',_,_⟩ :=
    exists_complete_correspondence_of_adjacent_comparisons_varying_retained P J C B
  let := hc
  let := hs
  obtain ⟨L,hLA,hJL,hnull,G,ν,e,he,hfull,hlim⟩ :=
    D.exists_conull_limit_within_of_increasing_summable_comparisons
      (fun n => (P n).conjugate) J hJ B' hr hr2
  let Q : MetricFlowPair.{u} A := ⟨L,hLA,hnull,G,ν,hfull⟩
  refine ⟨Q,hJL,fun k => ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim k)
    (fun _ => bot_le) (fun n => fDistance_le_adjoinFlow_within P D Q e he n)
end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair
universe u
/-- A sequence intrinsically Cauchy for EACH set in an increasing countable
family has ONE actual limiting pair defined on their entire union, with
intrinsic convergence of the ENTIRE sequence for EVERY stage. No interval,
finite-volume, concentration or moment hypothesis is imposed. -/
theorem exists_limit_of_increasing_cauchy {A : Set ℝ} (P : ℕ → MetricFlowPair.{u} A)
    (J : ℕ → Set ℝ) (hJ : Monotone J)
    (hc : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      fDistance (P i) (P j) (J k) ≤ ENNReal.ofReal ε) :
    ∃ Q : MetricFlowPair.{u} A, Q.IsFullyDefinedOn (⋃ k, J k) ∧
      ∀ k, Tendsto (fun n => fDistance (P n) Q (J k)) atTop (𝓝 0) := by
  classical
  let r (n : ℕ) : ℝ := (1 / 2) ^ n
  have hpos (n : ℕ) : 0 < r n := pow_pos (by norm_num) n
  have hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞ := by
    simp only [r, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (tsum_geometric_lt_top.mpr (by norm_num)).ne
  have hr2 : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞ := by
    simp_rw [r, pow_right_comm (1 / 2 : ℝ) _ 2, ENNReal.ofReal_pow (sq_nonneg _)]
    exact (tsum_geometric_lt_top.mpr (by norm_num)).ne
  obtain ⟨φ, hφ, C, ⟨B⟩⟩ := exists_subsequence_comparisons_of_increasing_cauchy P J hc r hpos
  obtain ⟨Q, hQ, hsub⟩ :=
    exists_limit_of_increasing_summable_adjacent_comparisons (P ∘ φ) J hJ C B hr hr2
  refine ⟨Q, hQ, fun k₀ => ?_⟩
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨a, _, ha', haε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have ha : 0 < a := ENNReal.ofReal_pos.mp ha'
  obtain ⟨N, hN⟩ := hc k₀ (a / 2) (half_pos ha)
  obtain ⟨k, hk, hkφ⟩ := (((hsub k₀).eventually_lt_const
    (ENNReal.ofReal_pos.mpr (half_pos ha))).and
      (hφ.tendsto_atTop.eventually (eventually_ge_atTop N))).exists
  filter_upwards [eventually_ge_atTop N] with n hn
  calc
    _ ≤ fDistance (P n) (P (φ k)) (J k₀) +
        fDistance (P (φ k)) Q (J k₀) := fDistance_triangle _ _ _ (J k₀)
    _ ≤ ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) := add_le_add (hN n hn (φ k) hkφ) hk.le
    _ = ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ ε := haε.le
end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair
universe u
/-- The same intrinsic hypotheses construct ONE actual limit and ONE complete
separable correspondence realizing convergence for EVERY retained stage. All
original source time domains and the entire actual limit domain are embedded. -/
theorem exists_convergesWithin_of_increasing_cauchy {A : Set ℝ}
    (P : ℕ → MetricFlowPair.{u} A) (J : ℕ → Set ℝ) (hJ : Monotone J)
    (hc : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      fDistance (P i) (P j) (J k) ≤ ENNReal.ofReal ε) :
    ∃ Q : MetricFlowPair.{u} A, Q.IsFullyDefinedOn (⋃ k, J k) ∧
      ∃ C : MetricFlow.Correspondence.{u, u} (fun o => (sequenceFamily P Q o).flow) A,
        (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
        (∀ n, C.times (some n) = (P n).times) ∧ C.times none = Q.times ∧
        ∀ k, ConvergesWithin (sequenceFamily P Q) C (J k) := by
  obtain ⟨Q,hQ,hlim⟩ := exists_limit_of_increasing_cauchy P J hJ hc
  obtain ⟨C,hc,hs,ht,hnone,hconv⟩ := exists_convergesWithin_increasing P Q J hJ hlim
  exact ⟨Q,hQ,C,hc,hs,ht,hnone,hconv⟩
end Bamler.MetricFlowPair

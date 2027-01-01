/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.Bamler.MetricFlow.PairStarGluing
import RicciFlow.Bamler.MetricFlow.CorrespondenceBinaryModel
import RicciFlow.Order.OrdConnectedExhaustion
import RicciFlow.Order.Filter.DiagonalEventually
import Mathlib.Analysis.SpecificLimits.Basic
/-! # Realizing convergence on compact time-intervals in one correspondence
Journal Theorem 6.6. Local intrinsic convergence of the actual restricted pairs
on every compact subinterval of the limiting interval yields ONE actual complete
separable correspondence of the original flows in which the pairs converge on
compact time-intervals, uniformly over every set of an increasing family.
-/
open Set Function TopologicalSpace MeasureTheory Filter
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow.Correspondence
universe u
variable {I : Option ℕ → Set ℝ}

/-- An actual binary correspondence of two restricted pairs as a correspondence
of the original flows over the same window, with the same fibers and maps. -/
private def liftRestricted (P : ∀ o, MetricFlowPair.{u} (I o)) (n : ℕ) {K : Set ℝ}
    (h₁ : K ⊆ I (some n)) (h₂ : K ⊆ I none)
    (C : BinaryCorrespondence.{u, u} ((P (some n)).restrict h₁) ((P none).restrict h₂)) :
    MetricFlow.Correspondence.{u, u} (fun b => (P (starIndex n b)).flow) K where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain b := by cases b <;> exact fun t ht => (C.subset_domain _ ht).2
  subset_ambient := C.subset_ambient
  embedding b := by cases b <;> exact C.embedding _
  isometry_embedding b := by cases b <;> exact C.isometry_embedding _

/-- The same actual comparison, read for the original pairs. -/
private def liftRestrictedComparison (P : ∀ o, MetricFlowPair.{u} (I o)) (n : ℕ) {K : Set ℝ}
    (h₁ : K ⊆ I (some n)) (h₂ : K ⊆ I none)
    (C : BinaryCorrespondence.{u, u} ((P (some n)).restrict h₁) ((P none).restrict h₂))
    {J : Set ℝ} {r : ℝ}
    (B : C.AdmissibleComparison false true ((P (some n)).restrict h₁).conjugate
      ((P none).restrict h₂).conjugate J r) :
    (liftRestricted P n h₁ h₂ C).AdmissibleComparison false true
      (P (some n)).conjugate (P none).conjugate J r :=
  ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
    B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩

/-- The correspondence with no embedded times, used for finitely many early terms. -/
private def emptyStar (P : ∀ o, MetricFlowPair.{u} (I o)) (n : ℕ) :
    MetricFlow.Correspondence.{u, u} (fun b => (P (starIndex n b)).flow) (I none) where
  Space _ := ULift.{u} Empty
  metric _ := inferInstance
  times _ := ∅
  subset_domain _ := empty_subset _
  subset_ambient _ := empty_subset _
  embedding _ t := False.elim t.2
  isometry_embedding _ t := False.elim t.2

/-- Journal Theorem 6.6 with an increasing family of retained sets. The limiting
ambient domain is an interval; source domains may differ. For every retained set
and every compact subinterval of the limit domain, assume that eventually the
subinterval lies in the source domain and the actual restricted pairs have small
intrinsic distance retaining the interval part of the set. Then ONE actual
complete separable correspondence of the original flows over the limit domain,
containing the entire actual limit domain, realizes convergence on compact
time-intervals uniformly over EVERY set of the family. Eventual inclusion is
not strengthened to all indices, and no compatible local correspondences are
assumed. -/
theorem exists_convergesWithinOnCompacts_increasing
    (P : ∀ o, MetricFlowPair.{u} (I o)) (hI : (I none).OrdConnected)
    (J : ℕ → Set ℝ) (hJ : Monotone J)
    (hlim : ∀ (k : ℕ) (a b : ℝ) (hab : Icc a b ⊆ I none) (ε : ℝ≥0∞), 0 < ε →
      ∀ᶠ n in atTop, ∃ h : Icc a b ⊆ I (some n),
        fDistance ((P (some n)).restrict h) ((P none).restrict hab) (J k ∩ Icc a b) < ε) :
    ∃ D : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) (I none),
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      D.times none = (P none).times ∧ ∀ k, ConvergesWithinOnCompacts P D (J k) := by
  classical
  obtain ⟨a, b, -, -, hsub, hcof⟩ := hI.exists_Icc_exhaustion
  let r (m : ℕ) : ℝ := (1 / 2) ^ m
  have hr (m : ℕ) : 0 < r m := pow_pos (by norm_num) m
  have hev (m : ℕ) : ∀ᶠ n in atTop, ∃ h : Icc (a m) (b m) ⊆ I (some n),
      fDistance ((P (some n)).restrict h) ((P none).restrict (hsub m))
        (J m ∩ Icc (a m) (b m)) < ENNReal.ofReal (r m) :=
    hlim m (a m) (b m) (hsub m) _ (ENNReal.ofReal_pos.mpr (hr m))
  obtain ⟨κ, hκ, hh⟩ := Filter.exists_diagonal_eventually hev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hh
  have hex (n : ℕ) : ∃ S : MetricFlow.Correspondence.{u, u}
      (fun b => (P (starIndex n b)).flow) (I none),
      N ≤ n → ∀ W : Set ℝ, MeasurableSet W → W ⊆ Icc (a (κ n)) (b (κ n)) →
        Nonempty ((S.restrictTime (inter_subset_left : I none ∩ W ⊆ I none)).AdmissibleComparison
          false true (P (some n)).conjugate (P none).conjugate (J (κ n) ∩ W) (r (κ n))) := by
    by_cases hn : N ≤ n
    · obtain ⟨h₁, hd⟩ := hN n hn
      obtain ⟨C', s, ⟨B'⟩, hs⟩ := (fDistance_lt_iff_comparison _ _ _).mp hd
      have hsr : s ≤ r (κ n) := ((ENNReal.ofReal_lt_ofReal_iff (hr _)).mp hs).le
      refine ⟨(liftRestricted P n h₁ (hsub (κ n)) C').extendAmbient (hsub (κ n)),
        fun _ W hW hWK => ⟨?_⟩⟩
      exact ((liftRestrictedComparison P n h₁ (hsub (κ n)) C'
        (B'.monoRadius hsr)).extendAmbientWindow (hsub (κ n)) hW hWK).monoRetained
          fun t ht => ⟨⟨ht.1, hWK ht.2⟩, ht.2⟩
    · exact ⟨emptyStar P n, fun h => absurd h hn⟩
  choose S hS using hex
  choose D' hDt hDc hDs ha using fun n => (S n).exists_binary_model
  let : ∀ n t, SeparableSpace ((D' n).Space t) := hDs
  obtain ⟨D, hc, hs, -, hnone, ⟨e⟩⟩ :=
    exists_complete_separable_star_gluing (F := fun o => (P o).flow) D'
  refine ⟨D, hc, hs, hnone.trans (inter_eq_left.mpr (P none).subset), fun k => ?_⟩
  refine (convergesWithinOnCompacts_iff P D (J k)).mpr fun a' b' hab' =>
    ⟨measure_mono_null (fun t ht => (ht.2 (hab' ht.1)).elim) measure_empty,
      (hlim k a' b' hab' 1 one_pos).mono fun _ hn => hn.1, ?_⟩
  have hrzero : Tendsto (fun n => ENNReal.ofReal (r (κ n))) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n => r (κ n)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp hκ
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop N, hκ.eventually (eventually_ge_atTop k),
    hκ.eventually (hcof a' b' hab'), hrzero.eventually_lt_const hε] with n hn hkn hwin hbound
  let B₁ := Classical.choice (hS n hn (Icc a' b') measurableSet_Icc hwin)
  let a₀ := Classical.choice (ha n)
  let B₂ := ((B₁.monoRetained (inter_subset_inter_left _ (hJ hkn))).comapAmbient
    (a₀.restrictTime inter_subset_left)
    (fun c t ht => ⟨by rw [hDt n c]; exact ht.1, ht.2⟩)).mapAmbient
      ((e n).restrictTime inter_subset_left)
  have hB₃ : (D.restrictTime (inter_subset_left : I none ∩ Icc a' b' ⊆ I none)).fDistanceWithin
      (some n) none (P (some n)).conjugate (P none).conjugate (J k ∩ Icc a' b') ≤
        ENNReal.ofReal (r (κ n)) :=
    MetricFlow.Correspondence.fDistanceWithin_le_of_comparison
      (AdmissibleComparison.ofReindex (C := D.restrictTime inter_subset_left)
        (a := false) (b := true) (starIndex n) B₂)
  exact hB₃.trans hbound.le

/-- Journal Theorem 6.6 for one retained set: local intrinsic convergence of the
actual restricted pairs on compact subintervals is realized as convergence on
compact time-intervals within ONE actual complete separable correspondence. -/
theorem exists_convergesWithinOnCompacts
    (P : ∀ o, MetricFlowPair.{u} (I o)) (hI : (I none).OrdConnected) (J : Set ℝ)
    (hlim : ∀ (a b : ℝ) (hab : Icc a b ⊆ I none) (ε : ℝ≥0∞), 0 < ε →
      ∀ᶠ n in atTop, ∃ h : Icc a b ⊆ I (some n),
        fDistance ((P (some n)).restrict h) ((P none).restrict hab) (J ∩ Icc a b) < ε) :
    ∃ D : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) (I none),
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      D.times none = (P none).times ∧ ConvergesWithinOnCompacts P D J := by
  obtain ⟨D, hc, hs, hnone, hconv⟩ := exists_convergesWithinOnCompacts_increasing P hI
    (fun _ => J) monotone_const (fun _ => hlim)
  exact ⟨D, hc, hs, hnone, hconv 0⟩
end Bamler.MetricFlowPair

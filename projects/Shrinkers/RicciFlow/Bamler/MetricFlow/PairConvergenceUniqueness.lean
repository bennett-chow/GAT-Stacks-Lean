/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.Bamler.MetricFlow.PairSingletonTerminal
import RicciFlow.Bamler.MetricFlow.PairWindowComparisonLimits
import RicciFlow.Bamler.MetricFlow.PairIntrinsicTriangle
import RicciFlow.Bamler.MetricFlow.PairIntrinsicSymmetry
import RicciFlow.Bamler.MetricFlow.PairQuotient
import RicciFlow.Bamler.MetricFlow.ComparisonRetainGoodTimes
import RicciFlow.Bamler.MetricFlow.CorrespondenceStarGluing
import RicciFlow.Order.OrdConnectedExhaustion
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
/-! # Uniqueness of limits on compact time-intervals
Journal Lemma 6.4. Window within-distances bound the intrinsic distance of the
actual restricted pairs. Two limits on compact time-intervals of the same
sequence are related by ONE actual almost-everywhere flow isometry preserving the
distinguished probabilities and every ordered kernel, retaining J.
-/
open Set Function MeasureTheory Filter
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow.Correspondence
universe u v w
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ}

/-- An actual correspondence of the original flows over a window, read as a
binary correspondence of the actual restricted pairs over that window. -/
private def toRestrictedBinary (P : ∀ o, MetricFlowPair.{u} (I o)) (n : ℕ) {W : Set ℝ}
    (D : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) W)
    (h₁ : W ⊆ I (some n)) (h₂ : W ⊆ I none) :
    BinaryCorrespondence.{u, v} ((P (some n)).restrict h₁) ((P none).restrict h₂) where
  Space := D.Space
  metric := D.metric
  times b := D.times (starIndex n b)
  subset_domain b := by
    cases b <;> exact fun t ht => Set.mem_inter (D.subset_ambient _ ht) (D.subset_domain _ ht)
  subset_ambient b := D.subset_ambient _
  embedding b := by cases b <;> exact D.embedding _
  isometry_embedding b := by cases b <;> exact D.isometry_embedding _

private def toRestrictedBinaryComparison (P : ∀ o, MetricFlowPair.{u} (I o)) (n : ℕ)
    {W : Set ℝ} (D : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) W)
    (h₁ : W ⊆ I (some n)) (h₂ : W ⊆ I none) {K : Set ℝ} {r : ℝ}
    (B : D.AdmissibleComparison (some n) none (P (some n)).conjugate (P none).conjugate K r) :
    (toRestrictedBinary P n D h₁ h₂).AdmissibleComparison false true
      ((P (some n)).restrict h₁).conjugate ((P none).restrict h₂).conjugate K r :=
  ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
    B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩

/-- On a compact window covered by the correspondence up to a null set and lying
in both pair domains, the intrinsic distance of the ACTUAL restricted pairs,
retaining the window part of J, is at most the window within-distance. -/
theorem fDistance_restrict_le_fDistanceWithin (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (n : ℕ) {a b : ℝ}
    (h₁ : Icc a b ⊆ I (some n)) (h₂ : Icc a b ⊆ I none) (hnull : volume (Icc a b \ A) = 0) :
    fDistance ((P (some n)).restrict h₁) ((P none).restrict h₂) (J ∩ Icc a b) ≤
      (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).fDistanceWithin (some n) none
        (P (some n)).conjugate (P none).conjugate (J ∩ Icc a b) := by
  apply le_fDistanceWithin
  intro r B
  have hnull' : volume (Icc a b \ (A ∩ Icc a b)) = 0 :=
    measure_mono_null (fun t (ht : t ∈ Icc a b \ (A ∩ Icc a b)) =>
      (⟨ht.1, fun h => ht.2 ⟨h, ht.1⟩⟩ : t ∈ Icc a b \ A)) hnull
  let D := (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).extendAmbient
    (inter_subset_right : A ∩ Icc a b ⊆ Icc a b)
  exact fDistance_le_of_comparison _ _ _ (toRestrictedBinary P n D h₁ h₂)
    (toRestrictedBinaryComparison P n D h₁ h₂ (B.extendAmbientConull inter_subset_right hnull'))

/-- The same source pairs with a second limiting pair. -/
def withLimit (P : ∀ o, MetricFlowPair.{u} (I o)) (Q : MetricFlowPair.{u} (I none)) :
    ∀ o, MetricFlowPair.{u} (I o)
  | some n => P (some n)
  | none => Q

/-- Journal Lemma 6.4. If the same actual source pairs converge on compact
time-intervals, over an interval limit domain, to two limiting pairs (possibly
within different correspondences, whose ambient slices may lie in different
universes), then ONE actual almost-everywhere flow isometry between the limits
preserves the distinguished probabilities and every ordered backward kernel, and
retains the part of J in the limit domain. No compatibility of local isometries
is assumed. -/
theorem ConvergesWithinOnCompacts.isAEIsometricOn_withLimit
    {P : ∀ o, MetricFlowPair.{u} (I o)} {Q : MetricFlowPair.{u} (I none)} {A₁ A₂ : Set ℝ}
    {C₁ : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A₁}
    {C₂ : MetricFlow.Correspondence.{u, w} (fun o => (withLimit P Q o).flow) A₂}
    (hI : (I none).OrdConnected) (h₁ : ConvergesWithinOnCompacts P C₁ J)
    (h₂ : ConvergesWithinOnCompacts (withLimit P Q) C₂ J) :
    (P none).IsAEIsometricOn Q (J ∩ I none) := by
  classical
  obtain ⟨a, b, -, -, hsub, hcof⟩ := hI.exists_Icc_exhaustion
  let K (m : ℕ) : Set ℝ := Icc (a m) (b m)
  -- the two limits have zero intrinsic distance on every exhaustion window
  have hzero (m : ℕ) : fDistance ((P none).restrict (hsub m)) (Q.restrict (hsub m))
      (J ∩ K m) = 0 := by
    obtain ⟨hn₁, hev₁, hl₁⟩ := h₁ (a m) (b m) (hsub m)
    obtain ⟨hn₂, -, hl₂⟩ := h₂ (a m) (b m) (hsub m)
    apply le_antisymm _ bot_le
    apply ge_of_tendsto (by simpa using hl₁.add hl₂)
    filter_upwards [hev₁] with n hn
    calc fDistance ((P none).restrict (hsub m)) (Q.restrict (hsub m)) (J ∩ K m)
        ≤ fDistance ((P none).restrict (hsub m)) ((P (some n)).restrict hn.1) (J ∩ K m) +
          fDistance ((P (some n)).restrict hn.1) (Q.restrict (hsub m)) (J ∩ K m) :=
        fDistance_triangle _ _ _ _
      _ ≤ _ := by
        rw [fDistance_comm ((P none).restrict (hsub m))]
        exact add_le_add (fDistance_restrict_le_fDistanceWithin P C₁ n hn.1 (hsub m) hn₁)
          (fDistance_restrict_le_fDistanceWithin (withLimit P Q) C₂ n hn.1 (hsub m) hn₂)
  let r (m : ℕ) : ℝ := (1 / 2) ^ m
  have hr (m : ℕ) : 0 < r m := pow_pos (by norm_num) m
  have hex (m : ℕ) : ∃ Cm : BinaryCorrespondence.{u, u} ((P none).restrict (hsub m))
      (Q.restrict (hsub m)), Nonempty (Cm.AdmissibleComparison false true
        ((P none).restrict (hsub m)).conjugate (Q.restrict (hsub m)).conjugate (J ∩ K m)
          (r m)) := by
    obtain ⟨Cm, s, ⟨Bm⟩, hs⟩ := (fDistance_lt_iff_comparison _ _ _).mp
      (show _ < ENNReal.ofReal (r m) by rw [hzero m]; exact ENNReal.ofReal_pos.mpr (hr m))
    exact ⟨Cm, ⟨Bm.monoRadius ((ENNReal.ofReal_lt_ofReal_iff (hr m)).mp hs).le⟩⟩
  choose Cm hBm using hex
  let C' (m : ℕ) := ofRestrictBinary (hsub m) (Cm m)
  let B' (m : ℕ) := ofRestrictBinaryComparison (hsub m) (Classical.choice (hBm m))
  -- Borel–Cantelli for the summable exceptional budgets
  let Z := limsup (fun m => (B' m).exceptional) atTop
  have hsum : (∑' m, volume (B' m).exceptional) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun m => (B' m).volume_le)
    simp_rw [r, pow_right_comm (1 / 2 : ℝ) _ 2, ENNReal.ofReal_pow (sq_nonneg _)]
    exact (tsum_geometric_lt_top.mpr (by norm_num)).ne
  have hZ : volume Z = 0 := measure_limsup_atTop_eq_zero hsum
  let G : Set ℝ := {t | t ∈ I none ∧ ∀ᶠ m in atTop, t ∈ K m \ (B' m).exceptional}
  have hGc : I none \ G ⊆ Z := by
    intro t ht
    by_contra hz
    have hnot : ∀ᶠ m in atTop, t ∉ (B' m).exceptional :=
      not_frequently.mp fun hf => hz ((mem_limsup_iff_frequently_mem).mpr hf)
    have hin : ∀ᶠ m in atTop, t ∈ K m := (hcof t t (by simpa using ht.1)).mono
      fun m hm => hm (left_mem_Icc.mpr le_rfl)
    exact ht.2 ⟨ht.1, (hin.and hnot).mono fun m hm => hm⟩
  have hG : G ⊆ (P none).times ∩ Q.times := by
    intro t ht
    obtain ⟨m, hm⟩ := ht.2.exists
    have hd := (B' m).defined hm
    exact ⟨(C' m).subset_domain false hd.1, (C' m).subset_domain true hd.2⟩
  have hrz : Tendsto (fun m => ENNReal.ofReal (r m)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨f, hf⟩ := exists_flow_isometry_of_vanishing_window_comparisons (P none) Q K C'
    (fun m => (B' m).retainGoodTimes (empty_subset _)) hrz G hG fun t ht => ht.2
  let φ : AEIsometry (P none) Q := {
    times := G
    subset_left := hG.trans inter_subset_left
    subset_right := hG.trans inter_subset_right
    null_left := measure_mono_null (fun t ht => hGc ⟨(P none).subset ht.1, ht.2⟩) hZ
    null_right := measure_mono_null (fun t ht => hGc ⟨Q.subset ht.1, ht.2⟩) hZ
    iso := f
    map_probability := fun t => congrArg
      (fun m : ProbabilityMeasure (Q.flow.Slice ⟨t, (hG t.2).2⟩) =>
        (m : Measure (Q.flow.Slice ⟨t, (hG t.2).2⟩))) (hf t) }
  refine ⟨φ, fun t ht => ⟨ht.2, ?_⟩⟩
  filter_upwards [hcof t t (by simpa using ht.2)] with m hm
  have htm : t ∈ K m := hm (left_mem_Icc.mpr le_rfl)
  exact ⟨htm, ((B' m).retained ⟨ht.1, htm⟩).2⟩
end Bamler.MetricFlowPair

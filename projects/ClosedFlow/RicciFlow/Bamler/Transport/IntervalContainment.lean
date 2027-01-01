/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.IntervalFiniteSlab

/-!
# Original-interval transport containment

Bamler I, arXiv:2008.07093v3, Proposition 9.4(a)--(d).
All neighborhoods use the same actual kernel and original source-time metric.
Only their past faces must be admitted. The upper time bounds are intersected
with the original interval, including when its upper endpoint is excluded.
The sole evolution input is the original super-Ricci inequality.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Transport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {J : Set ℝ}
  (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)

/-- Forward P* ball on the original time interval. -/
def transportForwardBallOn (p : TimePoint M J) (r : ℝ) : Set (TimePoint M J) :=
  transportNeighborhoodOn g K hK hJ p r 0 (r ^ 2)

/-- Backward P* ball on the original time interval. -/
def transportBackwardBallOn (p : TimePoint M J) (r : ℝ) : Set (TimePoint M J) :=
  transportNeighborhoodOn g K hK hJ p r (r ^ 2) 0

/-- Exact closed restriction of a forward ball, including its source face. -/
theorem transportForwardBallOn_preimage
    {a b : ℝ} (hsub : Icc a b ⊆ J) (hKclosed : IsEvolvingHeatKernel g a b K)
    (p : SlabPoint M a b) (r : ℝ) :
    timePointEmbedding hsub ⁻¹'
        transportForwardBallOn g K hK hJ (timePointEmbedding hsub p) r =
      transportForwardBall g K hKclosed p r :=
  transportNeighborhoodOn_preimage g K hK hJ hsub hKclosed p r 0 (r ^ 2)
    (by simpa only [sub_zero] using p.2.2.1)

/-- Exact closed restriction of a backward ball with its admitted past face. -/
theorem transportBackwardBallOn_preimage
    {a b : ℝ} (hsub : Icc a b ⊆ J) (hKclosed : IsEvolvingHeatKernel g a b K)
    (p : SlabPoint M a b) (r : ℝ) (hpast : a ≤ p.2.1 - r ^ 2) :
    timePointEmbedding hsub ⁻¹'
        transportBackwardBallOn g K hK hJ (timePointEmbedding hsub p) r =
      transportBackwardBall g K hKclosed p r :=
  transportNeighborhoodOn_preimage g K hK hJ hsub hKclosed p r (r ^ 2) 0 hpast

/-- Symmetry uses exactly the same actual source metric and probabilities. -/
theorem distanceAtOn_comm (p q : TimePoint M J) {s : ℝ}
    (hs : s ∈ J) (hsp : s ≤ p.2.1) (hsq : s ≤ q.2.1) :
    distanceAtOn g K hK hJ p q hs hsp hsq = distanceAtOn g K hK hJ q p hs hsq hsp := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  exact congrArg ENNReal.toReal (ProbabilityMeasure.wassersteinOne_comm _ _)

/-- The triangle inequality at the actual common original source time. -/
theorem distanceAtOn_triangle (p q z : TimePoint M J) {s : ℝ}
    (hs : s ∈ J) (hsp : s ≤ p.2.1) (hsq : s ≤ q.2.1) (hsz : s ≤ z.2.1) :
    distanceAtOn g K hK hJ p z hs hsp hsz ≤
      distanceAtOn g K hK hJ p q hs hsp hsq + distanceAtOn g K hK hJ q z hs hsq hsz := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  exact ProbabilityMeasure.wassersteinOne_toReal_triangle _ _ _

/-- Zero spatial radius has no members, including at equal times. -/
theorem transportNeighborhoodOn_zero_radius (p : TimePoint M J) (Tm Tp : ℝ) :
    transportNeighborhoodOn g K hK hJ p 0 Tm Tp = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro q ⟨_, _, _, _, hd⟩
  exact (not_lt_of_ge ENNReal.toReal_nonneg) hd

theorem transportNeighborhoodOn_zero_duration (p : TimePoint M J) (A : ℝ) :
    transportNeighborhoodOn g K hK hJ p A 0 0 =
      {q | q.2.1 = p.2.1 ∧ (riemannianEDistOf (g p.2.1) p.1 q.1).toReal < A} := by
  ext q
  constructor
  · rintro ⟨has, hsp, hsq, ht, hd⟩
    have htime : q.2.1 = p.2.1 := le_antisymm
      (by simpa only [add_zero] using ht) (by simpa only [sub_zero] using hsq)
    refine ⟨htime, ?_⟩
    simpa only [sub_zero, distanceAtOn_same_time g K hK hJ p q htime] using hd
  · rintro ⟨htime, hd⟩
    refine ⟨by simpa only [sub_zero] using p.2.2, by simp only [sub_zero, le_refl],
      by simpa only [sub_zero, htime] using (le_refl p.2.1),
      by simpa only [add_zero, htime] using (le_refl p.2.1), ?_⟩
    simpa only [sub_zero, distanceAtOn_same_time g K hK hJ p q htime] using hd


theorem mem_transportNeighborhoodOn_self (p : TimePoint M J)
    {A Tm Tp : ℝ} (hA : 0 < A) (hm : 0 ≤ Tm) (hp : 0 ≤ Tp)
    (ha : p.2.1 - Tm ∈ J) :
    p ∈ transportNeighborhoodOn g K hK hJ p A Tm Tp := by
  refine ⟨ha, by linarith, by linarith, by linarith, ?_⟩
  simpa only [distanceAtOn_self] using hA

variable [I.Boundaryless]
  (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
  (hSR : ∀ t ∈ interior J, ∀ (x : M) (v : TangentSpace I x),
    -2 * ricciTensor (g t) x v v ≤ deriv (fun u => (g u).inner x v v) t)

include hg hSR

/-- Backward contraction on the original interval, obtained from one actual
closed restriction. Equal comparison times require no positive time slab. -/
theorem distanceAtOn_mono (p q : TimePoint M J) {s r : ℝ}
    (hs : s ∈ J) (hsr : s ≤ r) (hrp : r ≤ p.2.1) (hrq : r ≤ q.2.1) :
    distanceAtOn g K hK hJ p q hs (hsr.trans hrp) (hsr.trans hrq) ≤
      distanceAtOn g K hK hJ p q (hJ.out hs p.2.2 ⟨hsr, hrp⟩) hrp hrq := by
  rcases hsr.eq_or_lt with h | h
  · subst r
    exact le_rfl
  · classical
    obtain ⟨b, hsb, hsub, hp, hq⟩ := TimePoint.exists_common_closed_slab hJ p hs
      (h.trans_le hrp) {q} (by
        intro z hz
        have hz' := Finset.mem_singleton.mp hz
        subst z
        exact hsr.trans hrq)
    have hq' := hq q (Finset.mem_singleton_self q)
    let p' : SlabPoint M s b := ⟨p.1, ⟨p.2.1, hp⟩⟩
    let q' : SlabPoint M s b := ⟨q.1, ⟨q.2.1, hq'⟩⟩
    have hKc := hK s b hsb hsub
    have hgc := metricFamilyLocallySmoothOn_of_locallySmoothOn hg hsub
    have hSRc (t : ℝ) (ht : t ∈ Ioo s b) (x : M) (v : TangentSpace I x) :
        -2 * ricciTensor (g t) x v v ≤ deriv (fun u => (g u).inner x v v) t :=
      hSR t (mem_interior.mpr ⟨Ioo s b, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, ht⟩) x v
    exact distanceAt_mono g K hKc hgc hSRc p' q' le_rfl hsr hrp hrq

theorem transportNeighborhoodOn_mono (p : TimePoint M J)
    {A A' Tm Tm' Tp Tp' : ℝ} (hA : A ≤ A') (hm : Tm ≤ Tm') (hp : Tp ≤ Tp')
    (has' : p.2.1 - Tm' ∈ J) :
    transportNeighborhoodOn g K hK hJ p A Tm Tp ⊆
      transportNeighborhoodOn g K hK hJ p A' Tm' Tp' := by
  rintro q ⟨has, hsp, hsq, ht, hd⟩
  have hsr : p.2.1 - Tm' ≤ p.2.1 - Tm := sub_le_sub_left hm _
  refine ⟨has', hsr.trans hsp, hsr.trans hsq, by linarith, ?_⟩
  exact (distanceAtOn_mono g K hK hJ hg hSR p q has' hsr hsp hsq).trans_lt (hd.trans_le hA)

theorem transportNeighborhoodOn_mem_reverse (p₁ p₂ : TimePoint M J)
    {A Tm Tp : ℝ} (hm : 0 ≤ Tm) (hp : 0 ≤ Tp)
    (hmem : p₁ ∈ transportNeighborhoodOn g K hK hJ p₂ A Tm Tp)
    (ha : p₁.2.1 - (Tm + Tp) ∈ J) :
    p₂ ∈ transportNeighborhoodOn g K hK hJ p₁ A (Tm + Tp) Tm := by
  rcases hmem with ⟨has, hsp, hsq, ht, hd⟩
  have hsr : p₁.2.1 - (Tm + Tp) ≤ p₂.2.1 - Tm := by linarith
  refine ⟨ha, by linarith, hsr.trans hsp, by linarith, ?_⟩
  rw [distanceAtOn_comm]
  exact (distanceAtOn_mono g K hK hJ hg hSR p₂ p₁ ha hsr hsp hsq).trans_lt hd

theorem transportNeighborhoodOn_subset_recenter (p₁ p₂ : TimePoint M J)
    {A Tm Tp : ℝ} (hm : 0 ≤ Tm) (hp : 0 ≤ Tp)
    (hmem : p₁ ∈ transportNeighborhoodOn g K hK hJ p₂ A Tm Tp)
    (ha : p₁.2.1 - (Tm + Tp) ∈ J) :
    transportNeighborhoodOn g K hK hJ p₂ A Tm Tp ⊆
      transportNeighborhoodOn g K hK hJ p₁ (2 * A) (Tm + Tp) (Tm + Tp) := by
  rcases hmem with ⟨has, hsp, hsp₁, ht₁, hd₁⟩
  rintro q ⟨_, _, hsq, htq, hdq⟩
  have hsr : p₁.2.1 - (Tm + Tp) ≤ p₂.2.1 - Tm := by linarith
  refine ⟨ha, by linarith, hsr.trans hsq, by linarith, ?_⟩
  have h₁ := (distanceAtOn_mono g K hK hJ hg hSR p₂ p₁ ha hsr hsp hsp₁).trans_lt hd₁
  have hq := (distanceAtOn_mono g K hK hJ hg hSR p₂ q ha hsr hsp hsq).trans_lt hdq
  rw [distanceAtOn_comm g K hK hJ p₂ p₁] at h₁
  have htri := distanceAtOn_triangle g K hK hJ p₁ p₂ q ha
    (hsr.trans hsp₁) (hsr.trans hsp) (hsr.trans hsq)
  linarith

theorem transportNeighborhoodOn_subset_add (p₁ p₂ : TimePoint M J)
    {A₁ A₂ Tm₁ Tm₂ Tp₁ Tp₂ : ℝ} (hm₁ : 0 ≤ Tm₁) (hm₂ : 0 ≤ Tm₂)
    (hmem : p₁ ∈ transportNeighborhoodOn g K hK hJ p₂ A₂ Tm₂ Tp₂)
    (ha : p₂.2.1 - (Tm₁ + Tm₂) ∈ J) :
    transportNeighborhoodOn g K hK hJ p₁ A₁ Tm₁ Tp₁ ⊆
      transportNeighborhoodOn g K hK hJ p₂ (A₁ + A₂) (Tm₁ + Tm₂) (Tp₁ + Tp₂) := by
  rcases hmem with ⟨has₂, hs₂, hsp₁, ht₁, hd₁⟩
  rintro q ⟨has₁, hs₁, hsq, htq, hdq⟩
  have hsr₁ : p₂.2.1 - (Tm₁ + Tm₂) ≤ p₁.2.1 - Tm₁ := by linarith
  have hsr₂ : p₂.2.1 - (Tm₁ + Tm₂) ≤ p₂.2.1 - Tm₂ := by linarith
  refine ⟨ha, by linarith, hsr₁.trans hsq, by linarith, ?_⟩
  have h₁ := (distanceAtOn_mono g K hK hJ hg hSR p₂ p₁ ha hsr₂ hs₂ hsp₁).trans_lt hd₁
  have hq := (distanceAtOn_mono g K hK hJ hg hSR p₁ q ha hsr₁ hs₁ hsq).trans_lt hdq
  have htri := distanceAtOn_triangle g K hK hJ p₂ p₁ q ha
    (hsr₂.trans hs₂) (hsr₂.trans hsp₁) (hsr₁.trans hsq)
  linarith


theorem transportBallOn_mem_reverse (p₁ p₂ : TimePoint M J)
    {r : ℝ} (hr : 0 ≤ r) (hmem : p₁ ∈ transportBallOn g K hK hJ p₂ r)
    (ha : p₁.2.1 - (Real.sqrt 2 * r) ^ 2 ∈ J) :
    p₂ ∈ transportBallOn g K hK hJ p₁ (Real.sqrt 2 * r) := by
  have hs : (Real.sqrt 2 * r) ^ 2 = r ^ 2 + r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hrad : r ≤ Real.sqrt 2 * r := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hpos := Real.sqrt_nonneg (2 : ℝ)
    have hone : 1 ≤ Real.sqrt 2 := by nlinarith
    exact le_mul_of_one_le_left hr hone
  have hm := transportNeighborhoodOn_mem_reverse g K hK hJ hg hSR p₁ p₂
    (sq_nonneg r) (sq_nonneg r) hmem (by simpa only [hs] using ha)
  exact transportNeighborhoodOn_mono g K hK hJ hg hSR p₁ hrad
    (by rw [hs]) (by rw [hs]; nlinarith [sq_nonneg r]) ha hm

theorem transportBallOn_subset_recenter (p₁ p₂ : TimePoint M J)
    {r : ℝ} (hmem : p₁ ∈ transportBallOn g K hK hJ p₂ r)
    (ha : p₁.2.1 - (2 * r) ^ 2 ∈ J) :
    transportBallOn g K hK hJ p₂ r ⊆ transportBallOn g K hK hJ p₁ (2 * r) := by
  have hdur : r ^ 2 + r ^ 2 ≤ (2 * r) ^ 2 := by nlinarith [sq_nonneg r]
  have hsub := transportNeighborhoodOn_subset_recenter g K hK hJ hg hSR p₁ p₂
    (sq_nonneg r) (sq_nonneg r) hmem
      (hJ.out ha p₁.2.2 ⟨by linarith, sub_le_self _ (add_nonneg (sq_nonneg r) (sq_nonneg r))⟩)
  exact hsub.trans (transportNeighborhoodOn_mono g K hK hJ hg hSR p₁ le_rfl hdur hdur ha)

theorem transportBallOn_subset_add (p₁ p₂ : TimePoint M J)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hmem : p₁ ∈ transportBallOn g K hK hJ p₂ r₂)
    (ha : p₂.2.1 - (r₁ + r₂) ^ 2 ∈ J) :
    transportBallOn g K hK hJ p₁ r₁ ⊆ transportBallOn g K hK hJ p₂ (r₁ + r₂) := by
  have hdur : r₁ ^ 2 + r₂ ^ 2 ≤ (r₁ + r₂) ^ 2 := by nlinarith [mul_nonneg hr₁ hr₂]
  have hsub := transportNeighborhoodOn_subset_add g K hK hJ hg hSR p₁ p₂
    (A₁ := r₁) (Tp₁ := r₁ ^ 2) (sq_nonneg r₁) (sq_nonneg r₂) hmem
      (hJ.out ha p₂.2.2 ⟨by linarith, sub_le_self _ (add_nonneg (sq_nonneg r₁) (sq_nonneg r₂))⟩)
  exact hsub.trans (transportNeighborhoodOn_mono g K hK hJ hg hSR p₂ le_rfl hdur hdur ha)

theorem transportForwardBallOn_subset_add (p₁ p₂ : TimePoint M J)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hmem : p₁ ∈ transportForwardBallOn g K hK hJ p₂ r₂) :
    transportForwardBallOn g K hK hJ p₁ r₁ ⊆
      transportForwardBallOn g K hK hJ p₂ (r₁ + r₂) := by
  have hdur : r₁ ^ 2 + r₂ ^ 2 ≤ (r₁ + r₂) ^ 2 := by nlinarith [mul_nonneg hr₁ hr₂]
  have hsub := transportNeighborhoodOn_subset_add g K hK hJ hg hSR p₁ p₂
    (A₁ := r₁) (Tp₁ := r₁ ^ 2) (Tm₁ := 0) le_rfl le_rfl hmem
    (by simpa only [zero_add, sub_zero] using p₂.2.2)
  exact hsub.trans (transportNeighborhoodOn_mono g K hK hJ hg hSR p₂ le_rfl
    (by simp only [zero_add, le_refl]) hdur (by simpa only [sub_zero] using p₂.2.2))

theorem transportBackwardBallOn_subset_add (p₁ p₂ : TimePoint M J)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hmem : p₁ ∈ transportBackwardBallOn g K hK hJ p₂ r₂)
    (ha : p₂.2.1 - (r₁ + r₂) ^ 2 ∈ J) :
    transportBackwardBallOn g K hK hJ p₁ r₁ ⊆
      transportBackwardBallOn g K hK hJ p₂ (r₁ + r₂) := by
  have hdur : r₁ ^ 2 + r₂ ^ 2 ≤ (r₁ + r₂) ^ 2 := by nlinarith [mul_nonneg hr₁ hr₂]
  have hsub := transportNeighborhoodOn_subset_add g K hK hJ hg hSR p₁ p₂
    (A₁ := r₁) (Tp₁ := 0) (sq_nonneg r₁) (sq_nonneg r₂) hmem
      (hJ.out ha p₂.2.2 ⟨by linarith, sub_le_self _ (add_nonneg (sq_nonneg r₁) (sq_nonneg r₂))⟩)
  exact hsub.trans (transportNeighborhoodOn_mono g K hK hJ hg hSR p₂ le_rfl hdur
    (by simp only [zero_add, le_refl]) ha)

private theorem neighborhoodOn_subset_of_intersection_at
    (p₁ p₂ : TimePoint M J) {A₁ A₂ Tm₁ Tm₂ Tp₁ Tp₂ Tm Tp : ℝ}
    (hi : (transportNeighborhoodOn g K hK hJ p₁ A₁ Tm₁ Tp₁ ∩
      transportNeighborhoodOn g K hK hJ p₂ A₂ Tm₂ Tp₂).Nonempty)
    (ha : p₂.2.1 - Tm ∈ J)
    (hstart₁ : p₂.2.1 - Tm ≤ p₁.2.1 - Tm₁)
    (hstart₂ : p₂.2.1 - Tm ≤ p₂.2.1 - Tm₂)
    (hend : p₁.2.1 + Tp₁ ≤ p₂.2.1 + Tp) :
    transportNeighborhoodOn g K hK hJ p₁ A₁ Tm₁ Tp₁ ⊆
      transportNeighborhoodOn g K hK hJ p₂ (2 * A₁ + A₂) Tm Tp := by
  rcases hi with ⟨w, ⟨_, hs₁, hw₁, _, hdw₁⟩, ⟨_, hs₂, hw₂, _, hdw₂⟩⟩
  rintro q ⟨_, _, hq, hqt, hdq⟩
  refine ⟨ha, hstart₂.trans hs₂, hstart₁.trans hq, hqt.trans hend, ?_⟩
  have h₁ := (distanceAtOn_mono g K hK hJ hg hSR p₁ w ha hstart₁ hs₁ hw₁).trans_lt hdw₁
  have h₂ := (distanceAtOn_mono g K hK hJ hg hSR p₂ w ha hstart₂ hs₂ hw₂).trans_lt hdw₂
  have h₃ := (distanceAtOn_mono g K hK hJ hg hSR p₁ q ha hstart₁ hs₁ hq).trans_lt hdq
  rw [distanceAtOn_comm g K hK hJ p₁ w] at h₁
  have ht₁ := distanceAtOn_triangle g K hK hJ p₂ w q ha
    (hstart₂.trans hs₂) (hstart₁.trans hw₁) (hstart₁.trans hq)
  have ht₂ := distanceAtOn_triangle g K hK hJ w p₁ q ha
    (hstart₁.trans hw₁) (hstart₁.trans hs₁) (hstart₁.trans hq)
  linarith

theorem transportBallOn_subset_of_inter_nonempty (p₁ p₂ : TimePoint M J)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hi : (transportBallOn g K hK hJ p₁ r₁ ∩ transportBallOn g K hK hJ p₂ r₂).Nonempty)
    (ha : p₂.2.1 - (2 * r₁ + r₂) ^ 2 ∈ J) :
    transportBallOn g K hK hJ p₁ r₁ ⊆ transportBallOn g K hK hJ p₂ (2 * r₁ + r₂) := by
  have hi' := hi
  obtain ⟨w, ⟨_, _, hw₁, hwt₁, _⟩, ⟨_, _, hw₂, hwt₂, _⟩⟩ := hi'
  have hdur : 2 * r₁ ^ 2 + r₂ ^ 2 ≤ (2 * r₁ + r₂) ^ 2 := by
    nlinarith [mul_nonneg hr₁ hr₂, sq_nonneg r₁]
  exact neighborhoodOn_subset_of_intersection_at g K hK hJ hg hSR p₁ p₂ hi ha
    (by linarith) (by nlinarith [sq_nonneg r₁]) (by linarith)

theorem transportForwardBallOn_subset_of_inter_nonempty (p₁ p₂ : TimePoint M J)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (ht : p₂.2.1 ≤ p₁.2.1)
    (hi : (transportForwardBallOn g K hK hJ p₁ r₁ ∩
      transportForwardBallOn g K hK hJ p₂ r₂).Nonempty) :
    transportForwardBallOn g K hK hJ p₁ r₁ ⊆
      transportForwardBallOn g K hK hJ p₂ (2 * r₁ + r₂) := by
  have hi' := hi
  obtain ⟨w, ⟨_, _, hw₁, _, _⟩, ⟨_, _, _, hwt₂, _⟩⟩ := hi'
  have hdur : r₁ ^ 2 + r₂ ^ 2 ≤ (2 * r₁ + r₂) ^ 2 := by
    nlinarith [mul_nonneg hr₁ hr₂, sq_nonneg r₁]
  exact neighborhoodOn_subset_of_intersection_at g K hK hJ hg hSR p₁ p₂ hi
    (by simpa only [sub_zero] using p₂.2.2) (by simpa only [sub_zero] using ht)
    le_rfl (by linarith)

theorem transportBackwardBallOn_subset_of_inter_nonempty (p₁ p₂ : TimePoint M J)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (ht : p₁.2.1 ≤ p₂.2.1)
    (hi : (transportBackwardBallOn g K hK hJ p₁ r₁ ∩
      transportBackwardBallOn g K hK hJ p₂ r₂).Nonempty)
    (ha : p₂.2.1 - (2 * r₁ + r₂) ^ 2 ∈ J) :
    transportBackwardBallOn g K hK hJ p₁ r₁ ⊆
      transportBackwardBallOn g K hK hJ p₂ (2 * r₁ + r₂) := by
  have hi' := hi
  obtain ⟨w, ⟨_, _, _, hwt₁, _⟩, ⟨_, _, hw₂, _, _⟩⟩ := hi'
  have hdur : r₁ ^ 2 + r₂ ^ 2 ≤ (2 * r₁ + r₂) ^ 2 := by
    nlinarith [mul_nonneg hr₁ hr₂, sq_nonneg r₁]
  exact neighborhoodOn_subset_of_intersection_at g K hK hJ hg hSR p₁ p₂ hi ha
    (by linarith) (by nlinarith [sq_nonneg r₁]) (by simpa only [add_zero] using ht)

end RicciFlow.Bamler.Transport

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.TransportDistance
/-!
# Actual transport parabolic neighborhoods on a flow slab

Conditional on one explicit kernel contract, these are Bamler's transport neighborhoods.
Space inequalities are strict and time intervals are closed relative to the slab.
Source: arXiv:2008.07093v3, Definitions 9.2–9.3 and Proposition 9.4;
blueprint def:pstar and prop:pstar-containment, iteration136.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Transport
/-- A space-time point in a closed slab of the given flow. -/
abbrev SlabPoint (M : Type*) (a b : ℝ) := M × Icc a b
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {a b : ℝ}
  (hK : IsEvolvingHeatKernel g a b K)
/-- Actual transport distance at a common earlier time, with both poles in the flow slab. -/
def distanceAt (p q : SlabPoint M a b) {s : ℝ}
    (has : a ≤ s) (hsp : s ≤ p.2.1) (hsq : s ≤ q.2.1) : ℝ :=
  conjugateKernelDistance g K hK has hsp p.2.2.2 hsq q.2.2.2 p.1 q.1
/-- The transport parabolic neighborhood has strict space and closed time bounds.
Invalid earlier times have no members; no kernel value outside its domain is invented. -/
def transportNeighborhood (p : SlabPoint M a b) (A Tminus Tplus : ℝ) :
    Set (SlabPoint M a b) :=
  {q | ∃ (has : a ≤ p.2.1 - Tminus) (hsp : p.2.1 - Tminus ≤ p.2.1)
      (hsq : p.2.1 - Tminus ≤ q.2.1),
    q.2.1 ≤ p.2.1 + Tplus ∧ distanceAt g K hK p q has hsp hsq < A}
/-- Symmetric transport parabolic ball. Its source convention uses r > 0. -/
def transportBall (p : SlabPoint M a b) (r : ℝ) : Set (SlabPoint M a b) :=
  transportNeighborhood g K hK p r (r ^ 2) (r ^ 2)
/-- Forward transport parabolic ball. -/
def transportForwardBall (p : SlabPoint M a b) (r : ℝ) : Set (SlabPoint M a b) :=
  transportNeighborhood g K hK p r 0 (r ^ 2)
/-- Backward transport parabolic ball. -/
def transportBackwardBall (p : SlabPoint M a b) (r : ℝ) : Set (SlabPoint M a b) :=
  transportNeighborhood g K hK p r (r ^ 2) 0
/-- Ordinary parabolic neighborhood, with the spatial metric frozen at the center time. -/
def ordinaryNeighborhood (p : SlabPoint M a b) (A Tminus Tplus : ℝ) :
    Set (SlabPoint M a b) :=
  {q | p.2.1 - Tminus ≤ q.2.1 ∧ q.2.1 ≤ p.2.1 + Tplus ∧
    (riemannianEDistOf (g p.2.1) p.1 q.1).toReal < A}

theorem distanceAt_nonneg (p q : SlabPoint M a b) {s : ℝ}
    (has : a ≤ s) (hsp : s ≤ p.2.1) (hsq : s ≤ q.2.1) :
    0 ≤ distanceAt g K hK p q has hsp hsq :=
  conjugateKernelDistance_nonneg g K hK has hsp p.2.2.2 hsq q.2.2.2 p.1 q.1

theorem distanceAt_comm (p q : SlabPoint M a b) {s : ℝ}
    (has : a ≤ s) (hsp : s ≤ p.2.1) (hsq : s ≤ q.2.1) :
    distanceAt g K hK p q has hsp hsq = distanceAt g K hK q p has hsq hsp :=
  conjugateKernelDistance_comm g K hK has hsp p.2.2.2 hsq q.2.2.2 p.1 q.1

theorem distanceAt_self (p : SlabPoint M a b) {s : ℝ}
    (has : a ≤ s) (hsp : s ≤ p.2.1) : distanceAt g K hK p p has hsp hsp = 0 :=
  conjugateKernelDistance_self g K hK has hsp p.2.2.2 p.1

theorem distanceAt_triangle (p q z : SlabPoint M a b) {s : ℝ}
    (has : a ≤ s) (hsp : s ≤ p.2.1) (hsq : s ≤ q.2.1) (hsz : s ≤ z.2.1) :
    distanceAt g K hK p z has hsp hsz ≤
      distanceAt g K hK p q has hsp hsq + distanceAt g K hK q z has hsq hsz :=
  conjugateKernelDistance_triangle g K hK has hsp p.2.2.2 hsq q.2.2.2
    hsz z.2.2.2 p.1 q.1 z.1

theorem distanceAt_same_time (p q : SlabPoint M a b) (ht : q.2.1 = p.2.1) :
    distanceAt g K hK p q p.2.2.1 le_rfl (le_of_eq ht.symm) =
      (riemannianEDistOf (g p.2.1) p.1 q.1).toReal := by
  rcases p with ⟨x, ⟨t, hat, htb⟩⟩
  rcases q with ⟨y, ⟨u, hau, hub⟩⟩
  dsimp at ht
  subst u
  exact conjugateKernelDistance_same_time g K hK hat htb x y

theorem transportNeighborhood_zero_radius (p : SlabPoint M a b) (Tm Tp : ℝ) :
    transportNeighborhood g K hK p 0 Tm Tp = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro q ⟨has, hsp, hsq, _, hd⟩
  exact (not_lt_of_ge (distanceAt_nonneg g K hK p q has hsp hsq)) hd

theorem transportNeighborhood_zero_duration (p : SlabPoint M a b) (A : ℝ) :
    transportNeighborhood g K hK p A 0 0 =
      {q | q.2.1 = p.2.1 ∧ (riemannianEDistOf (g p.2.1) p.1 q.1).toReal < A} := by
  ext q
  constructor
  · rintro ⟨has, hsp, hsq, ht, hd⟩
    have htime : q.2.1 = p.2.1 := le_antisymm
      (by simpa only [add_zero] using ht) (by simpa only [sub_zero] using hsq)
    refine ⟨htime, ?_⟩
    simpa only [sub_zero, distanceAt_same_time g K hK p q htime] using hd
  · rintro ⟨htime, hd⟩
    refine ⟨by simpa only [sub_zero] using p.2.2.1, by simp only [sub_zero, le_refl],
      by simpa only [sub_zero, htime] using (le_refl p.2.1),
      by simpa only [add_zero, htime] using (le_refl p.2.1), ?_⟩
    simpa only [sub_zero, distanceAt_same_time g K hK p q htime] using hd


theorem mem_transportNeighborhood_self (p : SlabPoint M a b)
    {A Tm Tp : ℝ} (hA : 0 < A) (hm : 0 ≤ Tm) (hp : 0 ≤ Tp)
    (ha : a ≤ p.2.1 - Tm) :
    p ∈ transportNeighborhood g K hK p A Tm Tp := by
  refine ⟨ha, by linarith, by linarith, by linarith, ?_⟩
  simpa only [distanceAt_self] using hA

theorem mem_transportBall_self (p : SlabPoint M a b)
    {r : ℝ} (hr : 0 < r) (ha : a ≤ p.2.1 - r ^ 2) :
    p ∈ transportBall g K hK p r :=
  mem_transportNeighborhood_self g K hK p hr (sq_nonneg r) (sq_nonneg r) ha


variable [I.Boundaryless]
  (hg : MetricFamilyLocallySmoothOn g a b)
  (hSR : ∀ t ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
    -2 * ricciTensor (g t) x v v ≤ deriv (fun u => (g u).inner x v v) t)

include hg hSR

theorem distanceAt_mono (p q : SlabPoint M a b) {s r : ℝ}
    (has : a ≤ s) (hsr : s ≤ r) (hrp : r ≤ p.2.1) (hrq : r ≤ q.2.1) :
    distanceAt g K hK p q has (hsr.trans hrp) (hsr.trans hrq) ≤
      distanceAt g K hK p q (has.trans hsr) hrp hrq := by
  apply hK.conjugateKernelDistance_mono hg has hsr hrp p.2.2.2 hrq q.2.2.2
  intro t ht x v
  exact hSR t ⟨has.trans_lt ht.1, ht.2.trans_le (hrp.trans p.2.2.2)⟩ x v

theorem transportNeighborhood_mono (p : SlabPoint M a b)
    {A A' Tm Tm' Tp Tp' : ℝ} (hA : A ≤ A') (hm : Tm ≤ Tm') (hp : Tp ≤ Tp')
    (has' : a ≤ p.2.1 - Tm') :
    transportNeighborhood g K hK p A Tm Tp ⊆
      transportNeighborhood g K hK p A' Tm' Tp' := by
  rintro q ⟨has, hsp, hsq, ht, hd⟩
  have hsr : p.2.1 - Tm' ≤ p.2.1 - Tm := sub_le_sub_left hm _
  refine ⟨has', hsr.trans hsp, hsr.trans hsq, by linarith, ?_⟩
  exact (distanceAt_mono g K hK hg hSR p q has' hsr hsp hsq).trans_lt (hd.trans_le hA)

theorem transportNeighborhood_mem_reverse (p₁ p₂ : SlabPoint M a b)
    {A Tm Tp : ℝ} (hm : 0 ≤ Tm) (hp : 0 ≤ Tp)
    (hmem : p₁ ∈ transportNeighborhood g K hK p₂ A Tm Tp)
    (ha : a ≤ p₁.2.1 - (Tm + Tp)) :
    p₂ ∈ transportNeighborhood g K hK p₁ A (Tm + Tp) Tm := by
  rcases hmem with ⟨has, hsp, hsq, ht, hd⟩
  have hsr : p₁.2.1 - (Tm + Tp) ≤ p₂.2.1 - Tm := by linarith
  refine ⟨ha, by linarith, hsr.trans hsp, by linarith, ?_⟩
  rw [distanceAt_comm]
  exact (distanceAt_mono g K hK hg hSR p₂ p₁ ha hsr hsp hsq).trans_lt hd

theorem transportNeighborhood_subset_recenter (p₁ p₂ : SlabPoint M a b)
    {A Tm Tp : ℝ} (hm : 0 ≤ Tm) (hp : 0 ≤ Tp)
    (hmem : p₁ ∈ transportNeighborhood g K hK p₂ A Tm Tp)
    (ha : a ≤ p₁.2.1 - (Tm + Tp)) :
    transportNeighborhood g K hK p₂ A Tm Tp ⊆
      transportNeighborhood g K hK p₁ (2 * A) (Tm + Tp) (Tm + Tp) := by
  rcases hmem with ⟨has, hsp, hsp₁, ht₁, hd₁⟩
  rintro q ⟨_, _, hsq, htq, hdq⟩
  have hsr : p₁.2.1 - (Tm + Tp) ≤ p₂.2.1 - Tm := by linarith
  refine ⟨ha, by linarith, hsr.trans hsq, by linarith, ?_⟩
  have h₁ := (distanceAt_mono g K hK hg hSR p₂ p₁ ha hsr hsp hsp₁).trans_lt hd₁
  have hq := (distanceAt_mono g K hK hg hSR p₂ q ha hsr hsp hsq).trans_lt hdq
  rw [distanceAt_comm g K hK p₂ p₁] at h₁
  have htri := distanceAt_triangle g K hK p₁ p₂ q ha
    (hsr.trans hsp₁) (hsr.trans hsp) (hsr.trans hsq)
  linarith

theorem transportNeighborhood_subset_add (p₁ p₂ : SlabPoint M a b)
    {A₁ A₂ Tm₁ Tm₂ Tp₁ Tp₂ : ℝ} (hm₁ : 0 ≤ Tm₁) (hm₂ : 0 ≤ Tm₂)
    (hmem : p₁ ∈ transportNeighborhood g K hK p₂ A₂ Tm₂ Tp₂)
    (ha : a ≤ p₂.2.1 - (Tm₁ + Tm₂)) :
    transportNeighborhood g K hK p₁ A₁ Tm₁ Tp₁ ⊆
      transportNeighborhood g K hK p₂ (A₁ + A₂) (Tm₁ + Tm₂) (Tp₁ + Tp₂) := by
  rcases hmem with ⟨has₂, hs₂, hsp₁, ht₁, hd₁⟩
  rintro q ⟨has₁, hs₁, hsq, htq, hdq⟩
  have hsr₁ : p₂.2.1 - (Tm₁ + Tm₂) ≤ p₁.2.1 - Tm₁ := by linarith
  have hsr₂ : p₂.2.1 - (Tm₁ + Tm₂) ≤ p₂.2.1 - Tm₂ := by linarith
  refine ⟨ha, by linarith, hsr₁.trans hsq, by linarith, ?_⟩
  have h₁ := (distanceAt_mono g K hK hg hSR p₂ p₁ ha hsr₂ hs₂ hsp₁).trans_lt hd₁
  have hq := (distanceAt_mono g K hK hg hSR p₁ q ha hsr₁ hs₁ hsq).trans_lt hdq
  have htri := distanceAt_triangle g K hK p₂ p₁ q ha
    (hsr₂.trans hs₂) (hsr₂.trans hsp₁) (hsr₁.trans hsq)
  linarith


theorem transportBall_mem_reverse (p₁ p₂ : SlabPoint M a b)
    {r : ℝ} (hr : 0 ≤ r) (hmem : p₁ ∈ transportBall g K hK p₂ r)
    (ha : a ≤ p₁.2.1 - (Real.sqrt 2 * r) ^ 2) :
    p₂ ∈ transportBall g K hK p₁ (Real.sqrt 2 * r) := by
  have hs : (Real.sqrt 2 * r) ^ 2 = r ^ 2 + r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hrad : r ≤ Real.sqrt 2 * r := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hpos := Real.sqrt_nonneg (2 : ℝ)
    have hone : 1 ≤ Real.sqrt 2 := by nlinarith
    exact le_mul_of_one_le_left hr hone
  have hm := transportNeighborhood_mem_reverse g K hK hg hSR p₁ p₂
    (sq_nonneg r) (sq_nonneg r) hmem (by simpa only [hs] using ha)
  exact transportNeighborhood_mono g K hK hg hSR p₁ hrad
    (by rw [hs]) (by rw [hs]; nlinarith [sq_nonneg r]) ha hm

theorem transportBall_subset_recenter (p₁ p₂ : SlabPoint M a b)
    {r : ℝ} (hmem : p₁ ∈ transportBall g K hK p₂ r)
    (ha : a ≤ p₁.2.1 - (2 * r) ^ 2) :
    transportBall g K hK p₂ r ⊆ transportBall g K hK p₁ (2 * r) := by
  have hdur : r ^ 2 + r ^ 2 ≤ (2 * r) ^ 2 := by nlinarith [sq_nonneg r]
  have hsub := transportNeighborhood_subset_recenter g K hK hg hSR p₁ p₂
    (sq_nonneg r) (sq_nonneg r) hmem (by linarith)
  exact hsub.trans (transportNeighborhood_mono g K hK hg hSR p₁ le_rfl hdur hdur ha)

theorem transportBall_subset_add (p₁ p₂ : SlabPoint M a b)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hmem : p₁ ∈ transportBall g K hK p₂ r₂)
    (ha : a ≤ p₂.2.1 - (r₁ + r₂) ^ 2) :
    transportBall g K hK p₁ r₁ ⊆ transportBall g K hK p₂ (r₁ + r₂) := by
  have hdur : r₁ ^ 2 + r₂ ^ 2 ≤ (r₁ + r₂) ^ 2 := by nlinarith [mul_nonneg hr₁ hr₂]
  have hsub := transportNeighborhood_subset_add g K hK hg hSR p₁ p₂
    (A₁ := r₁) (Tp₁ := r₁ ^ 2) (sq_nonneg r₁) (sq_nonneg r₂) hmem (by linarith)
  exact hsub.trans (transportNeighborhood_mono g K hK hg hSR p₂ le_rfl hdur hdur ha)

theorem transportForwardBall_subset_add (p₁ p₂ : SlabPoint M a b)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hmem : p₁ ∈ transportForwardBall g K hK p₂ r₂) :
    transportForwardBall g K hK p₁ r₁ ⊆
      transportForwardBall g K hK p₂ (r₁ + r₂) := by
  have hdur : r₁ ^ 2 + r₂ ^ 2 ≤ (r₁ + r₂) ^ 2 := by nlinarith [mul_nonneg hr₁ hr₂]
  have hsub := transportNeighborhood_subset_add g K hK hg hSR p₁ p₂
    (A₁ := r₁) (Tp₁ := r₁ ^ 2) (Tm₁ := 0) le_rfl le_rfl hmem
    (by simpa only [zero_add, sub_zero] using p₂.2.2.1)
  exact hsub.trans (transportNeighborhood_mono g K hK hg hSR p₂ le_rfl
    (by simp only [zero_add, le_refl]) hdur (by simpa only [sub_zero] using p₂.2.2.1))

theorem transportBackwardBall_subset_add (p₁ p₂ : SlabPoint M a b)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hmem : p₁ ∈ transportBackwardBall g K hK p₂ r₂)
    (ha : a ≤ p₂.2.1 - (r₁ + r₂) ^ 2) :
    transportBackwardBall g K hK p₁ r₁ ⊆
      transportBackwardBall g K hK p₂ (r₁ + r₂) := by
  have hdur : r₁ ^ 2 + r₂ ^ 2 ≤ (r₁ + r₂) ^ 2 := by nlinarith [mul_nonneg hr₁ hr₂]
  have hsub := transportNeighborhood_subset_add g K hK hg hSR p₁ p₂
    (A₁ := r₁) (Tp₁ := 0) (sq_nonneg r₁) (sq_nonneg r₂) hmem (by linarith)
  exact hsub.trans (transportNeighborhood_mono g K hK hg hSR p₂ le_rfl hdur
    (by simp only [zero_add, le_refl]) ha)

private theorem neighborhood_subset_of_intersection_at
    (p₁ p₂ : SlabPoint M a b) {A₁ A₂ Tm₁ Tm₂ Tp₁ Tp₂ Tm Tp : ℝ}
    (hi : (transportNeighborhood g K hK p₁ A₁ Tm₁ Tp₁ ∩
      transportNeighborhood g K hK p₂ A₂ Tm₂ Tp₂).Nonempty)
    (ha : a ≤ p₂.2.1 - Tm)
    (hstart₁ : p₂.2.1 - Tm ≤ p₁.2.1 - Tm₁)
    (hstart₂ : p₂.2.1 - Tm ≤ p₂.2.1 - Tm₂)
    (hend : p₁.2.1 + Tp₁ ≤ p₂.2.1 + Tp) :
    transportNeighborhood g K hK p₁ A₁ Tm₁ Tp₁ ⊆
      transportNeighborhood g K hK p₂ (2 * A₁ + A₂) Tm Tp := by
  rcases hi with ⟨w, ⟨_, hs₁, hw₁, _, hdw₁⟩, ⟨_, hs₂, hw₂, _, hdw₂⟩⟩
  rintro q ⟨_, _, hq, hqt, hdq⟩
  refine ⟨ha, hstart₂.trans hs₂, hstart₁.trans hq, hqt.trans hend, ?_⟩
  have h₁ := (distanceAt_mono g K hK hg hSR p₁ w ha hstart₁ hs₁ hw₁).trans_lt hdw₁
  have h₂ := (distanceAt_mono g K hK hg hSR p₂ w ha hstart₂ hs₂ hw₂).trans_lt hdw₂
  have h₃ := (distanceAt_mono g K hK hg hSR p₁ q ha hstart₁ hs₁ hq).trans_lt hdq
  rw [distanceAt_comm g K hK p₁ w] at h₁
  have ht₁ := distanceAt_triangle g K hK p₂ w q ha
    (hstart₂.trans hs₂) (hstart₁.trans hw₁) (hstart₁.trans hq)
  have ht₂ := distanceAt_triangle g K hK w p₁ q ha
    (hstart₁.trans hw₁) (hstart₁.trans hs₁) (hstart₁.trans hq)
  linarith

theorem transportBall_subset_of_inter_nonempty (p₁ p₂ : SlabPoint M a b)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hi : (transportBall g K hK p₁ r₁ ∩ transportBall g K hK p₂ r₂).Nonempty)
    (ha : a ≤ p₂.2.1 - (2 * r₁ + r₂) ^ 2) :
    transportBall g K hK p₁ r₁ ⊆ transportBall g K hK p₂ (2 * r₁ + r₂) := by
  have hi' := hi
  obtain ⟨w, ⟨_, _, hw₁, hwt₁, _⟩, ⟨_, _, hw₂, hwt₂, _⟩⟩ := hi'
  have hdur : 2 * r₁ ^ 2 + r₂ ^ 2 ≤ (2 * r₁ + r₂) ^ 2 := by
    nlinarith [mul_nonneg hr₁ hr₂, sq_nonneg r₁]
  exact neighborhood_subset_of_intersection_at g K hK hg hSR p₁ p₂ hi ha
    (by linarith) (by nlinarith [sq_nonneg r₁]) (by linarith)

theorem transportForwardBall_subset_of_inter_nonempty (p₁ p₂ : SlabPoint M a b)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (ht : p₂.2.1 ≤ p₁.2.1)
    (hi : (transportForwardBall g K hK p₁ r₁ ∩
      transportForwardBall g K hK p₂ r₂).Nonempty) :
    transportForwardBall g K hK p₁ r₁ ⊆
      transportForwardBall g K hK p₂ (2 * r₁ + r₂) := by
  have hi' := hi
  obtain ⟨w, ⟨_, _, hw₁, _, _⟩, ⟨_, _, _, hwt₂, _⟩⟩ := hi'
  have hdur : r₁ ^ 2 + r₂ ^ 2 ≤ (2 * r₁ + r₂) ^ 2 := by
    nlinarith [mul_nonneg hr₁ hr₂, sq_nonneg r₁]
  exact neighborhood_subset_of_intersection_at g K hK hg hSR p₁ p₂ hi
    (by simpa only [sub_zero] using p₂.2.2.1) (by simpa only [sub_zero] using ht)
    le_rfl (by linarith)

theorem transportBackwardBall_subset_of_inter_nonempty (p₁ p₂ : SlabPoint M a b)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (ht : p₁.2.1 ≤ p₂.2.1)
    (hi : (transportBackwardBall g K hK p₁ r₁ ∩
      transportBackwardBall g K hK p₂ r₂).Nonempty)
    (ha : a ≤ p₂.2.1 - (2 * r₁ + r₂) ^ 2) :
    transportBackwardBall g K hK p₁ r₁ ⊆
      transportBackwardBall g K hK p₂ (2 * r₁ + r₂) := by
  have hi' := hi
  obtain ⟨w, ⟨_, _, _, hwt₁, _⟩, ⟨_, _, hw₂, _, _⟩⟩ := hi'
  have hdur : r₁ ^ 2 + r₂ ^ 2 ≤ (2 * r₁ + r₂) ^ 2 := by
    nlinarith [mul_nonneg hr₁ hr₂, sq_nonneg r₁]
  exact neighborhood_subset_of_intersection_at g K hK hg hSR p₁ p₂ hi ha
    (by linarith) (by nlinarith [sq_nonneg r₁]) (by simpa only [add_zero] using ht)

end RicciFlow.Bamler.Transport

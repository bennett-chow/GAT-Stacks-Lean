/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPower

/-! # Attainment of the moving-disc maximum -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The centers belong to the open sheet X. Their compact containment
is required only for each fixed upper bound on u. The clock starts
at a positive regular restart of the original flow. -/
def nativeDiscFamily {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    (R : X → ℝ) (V : ℝ → X → E → ℝ) (u : ℝ → X → ℝ) (m : ℕ) (K A b M : ℝ) : Prop :=
  1 ≤ m ∧ 0 < K ∧ 0 ≤ A ∧ Continuous R ∧ (∀ x, R x ∈ Ioc (0 : ℝ) 1) ∧
  ContinuousOn (Function.uncurry u) (Ioc 0 b ×ˢ univ) ∧
  (∀ t ∈ Ioc 0 b, ∀ x, 1 ≤ u t x) ∧
  (∀ a : ℝ, ∃ S : Set X, IsCompact S ∧ ∀ t ∈ Ioc 0 b, ∀ x, u t x ≤ a → x ∈ S) ∧
  ContinuousOn (fun p : ℝ × X × E => V p.1 p.2.1 p.2.2)
    {p | p.1 ∈ Icc 0 b ∧ ‖p.2.2‖ ≤ R p.2.1} ∧
  (∀ t ∈ Icc 0 b, ∀ x, V t x 0 = 0) ∧
  (∀ t ∈ Ioc 0 b, ∀ x v, ‖v‖ ≤ R x → V t x v ≤ M) ∧
  ∀ t ∈ Ioc 0 b, ∀ x, M ≤ Real.exp (nativeDiscLogWeight u K m A t x) * R x ^ 2

/-- At a proper clock the logarithm is evaluated at the actual center. -/
def nativeDiscValue {X E : Type*} [NormedAddCommGroup E]
    (V : ℝ → X → E → ℝ) (u : ℝ → X → ℝ) (m : ℕ) (K A ε t : ℝ) (p : X × E) : ℝ :=
  V t p.1 p.2 - Real.exp (nativeDiscLogWeight u K m A t p.1) * ‖p.2‖ ^ 2 - ε * u t p.1

/-- The last time face is allowed, and the radial boundary is excluded. -/
def nativeDiscMaximumContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [ProperSpace E]
    (R : X → ℝ) (V : ℝ → X → E → ℝ) (u : ℝ → X → ℝ) (m : ℕ) (K A b M ε : ℝ),
    nativeDiscFamily R V u m K A b M → 0 < ε →
    let Q := nativeDiscValue V u m K A ε
    (∃ t ∈ Ioc 0 b, ∃ x v, ‖v‖ ≤ R x ∧ 0 < Q t (x, v)) →
    ∃ t ∈ Ioc 0 b, ∃ x v, ‖v‖ < R x ∧ 0 < Q t (x, v) ∧
      IsLocalMax (Q t) (x, v) ∧ IsLocalMaxOn (fun s => Q s (x, v)) (Iic t) t

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]

private theorem positive_region (m : ℕ) (V u r t K A M ε : ℝ)
    (ht : 0 < t) (hk : 0 < K) (ha : 0 ≤ A) (he : 0 < ε) (hu : 1 ≤ u) (hv : V ≤ M)
    (hp : 0 < V - Real.exp (Real.log K - m * Real.log t + A * (u + Real.log u)) *
      r ^ 2 - ε * u) :
    ε ≤ V ∧ u ≤ M / ε ∧ K * r ^ 2 ≤ t ^ m * M := by
  have hs := le_mul_of_one_le_right he.le hu
  have hr := Real.exp_pos (Real.log K - m * Real.log t + A * (u + Real.log u))
  have hh := mul_nonneg hr.le (sq_nonneg r)
  have hl : ε * u ≤ V := by linarith only [hp, hh]
  refine ⟨hs.trans hl, (le_div_iff₀ he).mpr (by rw [mul_comm]; exact hl.trans hv), ?_⟩
  have hu' : 0 ≤ u := zero_le_one.trans hu
  have hn := mul_nonneg ha (add_nonneg hu' (Real.log_nonneg hu))
  have h : Real.exp (Real.log K - m * Real.log t) * r ^ 2 ≤ M :=
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right hn)) (sq_nonneg r)).trans
      (by linarith only [hp, he, hs, hv])
  rw [← Real.log_pow, Real.exp_sub, Real.exp_log hk, Real.exp_log (pow_pos ht m),
    div_mul_eq_mul_div] at h
  exact ((div_le_iff₀ (pow_pos ht m)).mp h).trans_eq (mul_comm _ _)

private theorem value_continuous (V : ℝ → X → E → ℝ) (u : ℝ → X → ℝ) (m : ℕ)
    (K A ε : ℝ) (S : Set (ℝ × X × E))
    (hf : ContinuousOn (fun p : ℝ × X × E => V p.1 p.2.1 p.2.2) S)
    (hc : ContinuousOn (fun p : ℝ × X × E => u p.1 p.2.1) S)
    (ht : ∀ p ∈ S, 0 < p.1) (hu : ∀ p ∈ S, 1 ≤ u p.1 p.2.1) :
    ContinuousOn (fun p => nativeDiscValue V u m K A ε p.1 p.2) S := by
  have hlog := hc.log fun p hp => (zero_lt_one.trans_le (hu p hp)).ne'
  have htime : ContinuousOn (fun p : ℝ × X × E => Real.log p.1) S :=
    continuous_fst.continuousOn.log (fun p hp => (ht p hp).ne')
  have hB : ContinuousOn
      (fun p : ℝ × X × E => Real.exp (nativeDiscLogWeight u K m A p.1 p.2.1)) S :=
    ((continuousOn_const.sub (continuousOn_const.mul htime)).add
      (continuousOn_const.mul (hc.add hlog))).rexp
  exact (hf.sub (hB.mul (continuous_snd.snd.norm.pow 2).continuousOn)).sub
    (continuousOn_const.mul hc)

variable [T2Space X] [ProperSpace E]

private theorem disc_trap (R : X → ℝ) (V : ℝ → X → E → ℝ) (S : Set X)
    (m : ℕ) (K b M ε : ℝ) (hs : IsCompact S) (hr : Continuous R)
    (hv : ContinuousOn (fun p : ℝ × X × E => V p.1 p.2.1 p.2.2)
      {p | p.1 ∈ Icc 0 b ∧ ‖p.2.2‖ ≤ R p.2.1}) :
    IsCompact (((Icc (0 : ℝ) b ×ˢ S ×ˢ closedBall (0 : E) 1) ∩
      {p | ‖p.2.2‖ ≤ R p.2.1}) ∩ {p | K * ‖p.2.2‖ ^ 2 ≤ p.1 ^ m * M} ∩
        {p | ε ≤ V p.1 p.2.1 p.2.2}) := by
  have h₁ := (isCompact_Icc.prod (hs.prod (isCompact_closedBall (0 : E) 1)) :
      IsCompact (Icc (0 : ℝ) b ×ˢ S ×ˢ closedBall (0 : E) 1)).inter_right
    (isClosed_le continuous_snd.snd.norm (hr.comp continuous_snd.fst))
  have h₂ := h₁.inter_right (isClosed_le (continuous_const.mul (continuous_snd.snd.norm.pow 2))
    ((continuous_fst.pow m).mul continuous_const) :
      IsClosed {p : ℝ × X × E | K * ‖p.2.2‖ ^ 2 ≤ p.1 ^ m * M})
  exact h₂.of_isClosed_subset
    ((hv.mono (fun _ hp => ⟨hp.1.1.1, hp.1.2⟩)).preimage_isClosed_of_isClosed
    h₂.isClosed isClosed_Ici) inter_subset_left

/-- Hold ε fixed. On the closed region containing every positive
candidate, time zero would imply both v=0 and V≥ε. -/
theorem native_disc_maximum : nativeDiscMaximumContract := by
  intro X E _ _ _ _ R V u m K A b M ε hf he Q hp
  obtain ⟨hm, hk, ha, hr, hR, hc, hu, hS, hv, h0, hM, hB⟩ := hf
  obtain ⟨S, hs, hsub⟩ := hS (M / ε)
  let T : Set (ℝ × X × E) := (((Icc (0 : ℝ) b ×ˢ S ×ˢ closedBall (0 : E) 1) ∩
    {p | ‖p.2.2‖ ≤ R p.2.1}) ∩ {p | K * ‖p.2.2‖ ^ 2 ≤ p.1 ^ m * M} ∩
      {p | ε ≤ V p.1 p.2.1 p.2.2})
  have hT : IsCompact T := disc_trap R V S m K b M ε hs hr hv
  have ht (p : ℝ × X × E) (h : p ∈ T) : p.1 ∈ Ioc 0 b := by
    rcases p with ⟨t, x, v⟩
    have htb : t ∈ Icc (0 : ℝ) b := h.1.1.1.1
    refine ⟨htb.1.lt_of_ne ?_, htb.2⟩
    rintro rfl
    have hl : K * ‖v‖ ^ 2 ≤ (0 : ℝ) ^ m * M := h.1.2
    rw [zero_pow (Nat.ne_of_gt hm), zero_mul] at hl
    have hz : v = 0 := by
      by_contra hn
      exact (mul_pos hk (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge hl
    have hd : ε ≤ V 0 x v := h.2
    rw [hz, h0 0 htb x] at hd
    exact he.not_ge hd
  have hi (t : ℝ) (h : t ∈ Ioc 0 b) (x : X) (v : E)
      (hw : ‖v‖ ≤ R x) (hq : 0 < Q t (x, v)) : (t, x, v) ∈ T := by
    obtain ⟨h₁, h₂, h₃⟩ := positive_region m (V t x v) (u t x) ‖v‖ t K A M ε
      h.1 hk ha he (hu t h x) (hM t h x v hw) hq
    have hball : v ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.mpr (hw.trans (hR x).2)
    exact ⟨⟨⟨⟨⟨h.1.le, h.2⟩, hsub t h x h₂, hball⟩, hw⟩, h₃⟩, h₁⟩
  have huc : ContinuousOn (fun p : ℝ × X × E => u p.1 p.2.1) T :=
    hc.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (fun p h => ⟨ht p h, mem_univ _⟩)
  have hQ : ContinuousOn (fun p : ℝ × X × E => Q p.1 p.2) T :=
    value_continuous V u m K A ε T (hv.mono fun _ h => ⟨h.1.1.1.1, h.1.1.2⟩)
      huc (fun p h => (ht p h).1) (fun p h => hu _ (ht p h) _)
  obtain ⟨s, hs', y, w, hw, hq⟩ := hp
  have hy := hi s hs' y w hw hq
  obtain ⟨⟨t, x, v⟩, htx, hmax⟩ := hT.exists_isMaxOn ⟨_, hy⟩ hQ
  have ht' : t ∈ Ioc (0 : ℝ) b := ht _ htx
  have hpos : 0 < Q t (x, v) := hq.trans_le (hmax hy)
  have hv' : ‖v‖ < R x := by
    have hle : ‖v‖ ≤ R x := htx.1.1.2
    refine hle.lt_of_ne ?_
    intro heq
    have hz := hB t ht' x
    rw [← heq] at hz
    have hn := sub_nonpos.mpr ((hM t ht' x v hle).trans hz)
    exact (sub_pos.mp hpos).not_ge (hn.trans
      (mul_nonneg he.le (zero_le_one.trans (hu t ht' x))))
  have hglobal (s : ℝ) (h : s ∈ Ioc 0 b) (y : X) (w : E) (hw : ‖w‖ ≤ R y) :
      Q s (y, w) ≤ Q t (x, v) := by
    rcases le_or_gt (Q s (y, w)) 0 with hn | hn
    · exact hn.trans hpos.le
    · exact hmax (hi s h y w hw hn)
  refine ⟨t, ht', x, v, hv', hpos, ?_, ?_⟩
  · have ho : IsOpen {p : X × E | ‖p.2‖ < R p.1} :=
      isOpen_lt continuous_snd.norm (hr.comp continuous_fst)
    filter_upwards [ho.mem_nhds (show (x, v) ∈ _ from hv')] with p hp
    exact hglobal t ht' p.1 p.2 (le_of_lt hp)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht'.1),
      self_mem_nhdsWithin] with r hr hs
    exact hglobal r ⟨hr, le_trans hs ht'.2⟩ x v hv'.le

end DifferentialGeometry.PDE.RicciFlow
end

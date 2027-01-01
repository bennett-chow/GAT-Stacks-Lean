/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison for the outgoing determinant estimate.
-/
import OutgoingBarrier
import Batteries.Tactic.OpenPrivate

/-! # A time-dependent pole in the upper comparison

Mix the solution at time s with the potential sℓ of a semipositive form
in the same class. At spatial contact this costs only the factor 1 − δ
in the metric. The pole has nonpositive time derivative. On a slab with
left endpoint a > 0 the fixed pole δaℓ suffices to locate the maximum.
-/

open Set Filter
open scoped Topology
open private pole_max left_max_derivative from OutgoingBarrier

namespace MMPCheck.Projective

variable {G : Type*} [TopologicalSpace G]

/-- The speed test is needed only at a spatial maximum of the perturbed
excess. Remove the perturbation first, then let the initial time tend to zero. -/
theorem convex_barrier (T C : ℝ) (U P ℓ : G → ℝ) (F V : ℝ → G → ℝ) (ε : ℝ → ℝ)
    (hU : Continuous U) (hP : Continuous P) (hl : Continuous ℓ)
    (hP₀ : ∀ x, 0 ≤ 2 * P x + C) (hn : ∀ x, ℓ x ≤ 0)
    (hk : ∀ R, IsCompact {y | R ≤ ℓ y}) (hB : ∃ B : ℝ, ∀ x, |U x| ≤ B)
    (reg : ∀ a t, 0 < a → a < t → t < T →
      ContinuousOn (fun p : ℝ × G => F p.1 p.2) (Icc a t ×ˢ univ) ∧
      ∃ M : ℝ, ∀ s ∈ Icc a t, ∀ y, F s y ≤ M)
    (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (initial : ∀ᶠ a in 𝓝[>] 0, ∀ x, F a x - U x ≤ ε a)
    (hF : ∀ x s, s ∈ Ioo 0 T → HasDerivAt (fun r => F r x) (V s x) s) :
    let u := fun δ s x => (1 - δ) * F s x + δ * s * ℓ x - U x - s * (2 * P x + C)
    (∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ s ∈ Ioo 0 T, ∀ y,
      (∀ z, u δ s z ≤ u δ s y) → V s y < 2 * P y + C) →
    ∀ t ∈ Ioo 0 T, ∀ x, F t x ≤ U x + t * (2 * P x + C) := by
  intro u contact t ht x
  obtain ⟨B, hB⟩ := hB
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hδ₀ : Tendsto (fun δ : ℝ => 1 - δ) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
  have hremove : Tendsto (fun δ => u δ t x) (𝓝[>] 0)
      (𝓝 (F t x - U x - t * (2 * P x + C))) := by
    simpa only [u, one_mul, zero_mul, add_zero] using
      (((hδ₀.mul_const (F t x)).add ((hid.mul_const t).mul_const (ℓ x))).sub
        (tendsto_const_nhds (x := U x))).sub (tendsto_const_nhds (x := t * (2 * P x + C)))
  suffices h : F t x - U x - t * (2 * P x + C) ≤ 0 by linarith only [h]
  apply ge_of_tendsto hε
  filter_upwards [Ioo_mem_nhdsGT ht.1, initial] with a ha hi
  obtain ⟨hc, M, hM⟩ := reg a t ha.1 ha.2 ht.2
  have hinit : Tendsto (fun δ => (1 - δ) * ε a + δ * B) (𝓝[>] 0) (𝓝 (ε a)) := by
    simpa only [one_mul, zero_mul, add_zero] using (hδ₀.mul_const (ε a)).add (hid.mul_const B)
  apply le_of_tendsto_of_tendsto hremove hinit
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1), contact] with δ hδ htest
  have hd : 0 < 1 - δ := sub_pos.mpr hδ.2
  let w := fun s y => u δ s y - δ * a * ℓ y
  have hw : ContinuousOn (fun p : ℝ × G => w p.1 p.2) (Icc a t ×ˢ univ) := by
    dsimp only [w, u]
    exact ((((continuousOn_const.mul hc).add
      ((continuous_const.mul continuous_fst).mul (hl.comp continuous_snd)).continuousOn).sub
        (hU.comp continuous_snd).continuousOn).sub
          (continuous_fst.mul ((continuous_const.mul (hP.comp continuous_snd)).add
            continuous_const)).continuousOn).sub
              (continuous_const.mul (hl.comp continuous_snd)).continuousOn
  have hb : ∃ L : ℝ, ∀ s ∈ Icc a t, ∀ y, w s y ≤ L := by
    refine ⟨(1 - δ) * M + B, ?_⟩
    intro s hs y
    have he := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hδ.1.le (sub_nonneg.mpr hs.1)) (hn y)
    dsimp only [w, u]
    linarith only [he, mul_le_mul_of_nonneg_left (hM s hs y) hd.le,
      (neg_le_abs (U y)).trans (hB y), mul_nonneg (ha.1.le.trans hs.1) (hP₀ y)]
  obtain ⟨s, hs, y, hm⟩ := pole_max ha.2 (mul_pos hδ.1 ha.1) hw hb hl hk x
  simp only [w, sub_add_cancel] at hm
  have hsa : s = a := by
    by_contra hne
    have has : a < s := lt_of_le_of_ne hs.1 (Ne.symm hne)
    have hst : s ∈ Ioo 0 T := ⟨ha.1.trans has, hs.2.trans_lt ht.2⟩
    have hu : HasDerivAt (fun r => u δ r y)
        ((1 - δ) * V s y + δ * ℓ y - (2 * P y + C)) s := by
      have dv := (hF y s hst).const_mul (1 - δ)
      have de := ((hasDerivAt_id' s).const_mul δ).mul_const (ℓ y)
      have du := ((dv.add de).sub_const (U y)).sub ((hasDerivAt_id' s).mul_const (2 * P y + C))
      simp only [mul_one, one_mul] at du
      exact du
    have htime := left_max_derivative has hu (fun r hr => hm r ⟨hr.1, hr.2.trans hs.2⟩ y)
    have hv := htest s hst y (hm s hs)
    linarith only [htime, mul_lt_mul_of_pos_left hv hd,
      mul_nonpos_of_nonneg_of_nonpos hδ.1.le (hn y), mul_nonneg hδ.1.le (hP₀ y)]
  subst s
  apply (hm t (right_mem_Icc.mpr ha.2.le) x).trans
  dsimp only [u]
  linarith only [mul_le_mul_of_nonneg_left (hi y) hd.le,
    mul_le_mul_of_nonneg_left ((neg_le_abs (U y)).trans (hB y)) hδ.1.le,
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hδ.1.le ha.1.le) (hn y),
    mul_nonneg ha.1.le (hP₀ y)]

end MMPCheck.Projective

/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import OutgoingDomination
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact

/-! # The upper barrier for the outgoing determinant estimate

The spatial input at a contact is the determinant comparison with the loss
from the logarithmic pole. Its coefficient may depend on the proper slab.
The proof first removes the pole and only then approaches the initial time.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace MMPCheck.Projective

variable {G : Type*} [TopologicalSpace G]

private lemma pole_max {u : ℝ → G → ℝ} {a t δ : ℝ} (hat : a < t) (hδ : 0 < δ)
    (hc : ContinuousOn (fun p : ℝ × G => u p.1 p.2) (Icc a t ×ˢ univ))
    (hb : ∃ L : ℝ, ∀ s ∈ Icc a t, ∀ y, u s y ≤ L)
    {ℓ : G → ℝ} (hl : Continuous ℓ) (hk : ∀ R, IsCompact {y | R ≤ ℓ y}) (x : G) :
    ∃ s ∈ Icc a t, ∃ y, ∀ r ∈ Icc a t, ∀ z, u r z + δ * ℓ z ≤ u s y + δ * ℓ y := by
  obtain ⟨L, hL⟩ := hb
  let R := (u t x + δ * ℓ x - L) / δ
  let K := {y | R ≤ ℓ y}
  have hx : x ∈ K := by
    apply (div_le_iff₀' hδ).mpr
    linarith only [hL t (right_mem_Icc.mpr hat.le) x]
  have hc' : ContinuousOn (fun p : ℝ × G => u p.1 p.2 + δ * ℓ p.2) (Icc a t ×ˢ K) :=
    (hc.mono (fun _ h => ⟨h.1, mem_univ _⟩)).add
      (continuous_const.mul (hl.comp continuous_snd)).continuousOn
  have hxt : (t, x) ∈ Icc a t ×ˢ K := ⟨right_mem_Icc.mpr hat.le, hx⟩
  obtain ⟨⟨s, y⟩, hs, hm⟩ :=
    (isCompact_Icc.prod (hk R)).exists_isMaxOn ⟨(t, x), hxt⟩ hc'
  refine ⟨s, hs.1, y, ?_⟩
  intro r hr z
  by_cases hz : z ∈ K
  · exact hm (show (r, z) ∈ Icc a t ×ˢ K from ⟨hr, hz⟩)
  apply le_trans _ (hm hxt)
  have hle : ℓ z ≤ R := (lt_of_not_ge hz).le
  have h := (le_div_iff₀' hδ).mp hle
  linarith only [h, hL r hr z]

private lemma left_max_derivative {f : ℝ → ℝ} {a s v : ℝ}
    (has : a < s) (hd : HasDerivAt f v s) (hm : ∀ r ∈ Icc a s, f r ≤ f s) :
    0 ≤ v := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  have hlt : ∀ᶠ r : ℝ in 𝓝[<] s, r < s := self_mem_nhdsWithin
  filter_upwards [hlt, (lt_mem_nhds has).filter_mono nhdsWithin_le_nhds] with r hr ha
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm r ⟨ha.le, hr.le⟩)) (sub_nonpos.mpr hr.le)

/-- A spatial determinant estimate at a maximum on a fixed slice suffices.
The time test is proved also for a maximum at the last time in the slab. -/
theorem outgoing_upper_barrier (n : ℕ) (T C C₁ L : ℝ) (U P ℓ : G → ℝ)
    (F V : ℝ → G → ℝ) (ε : ℝ → ℝ)
    (hC : C₁ < Real.exp (C / 2)) (hP : ∀ x, L ≤ P x)
    (hl : Continuous ℓ) (hn : ∀ x, ℓ x ≤ 0) (hk : ∀ R, IsCompact {y | R ≤ ℓ y})
    (hε : Tendsto ε (𝓝[>] 0) (𝓝 0)) (initial : ∀ᶠ a in 𝓝[>] 0, ∀ x, F a x - U x ≤ ε a)
    (hF : ∀ x s, s ∈ Ioo 0 T → HasDerivAt (fun r => F r x) (V s x) s) :
    let u := fun s x => F s x - U x - (2 * P x + C) * s
    (∀ a t, 0 < a → a < t → t < T →
      ContinuousOn (fun p : ℝ × G => u p.1 p.2) (Icc a t ×ˢ univ) ∧
      ∃ M : ℝ, ∀ s ∈ Icc a t, ∀ x, u s x ≤ M) →
    (∀ a t, 0 < a → a < t → t < T → ∃ K : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ s ∈ Ioc a t, ∀ y, (∀ z, u s z + δ * ℓ z ≤ u s y + δ * ℓ y) →
        (1 - δ * K) ^ n * Real.exp (V s y / 2 - P y) ≤ C₁) →
    ∀ t ∈ Ioo 0 T, ∀ x, F t x - U x ≤ (2 * P x + C) * t := by
  intro u regular contact t ht x
  have hid : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have pos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hinit : Tendsto (fun a => ε a - (2 * L + C) * a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using hε.sub (hid.const_mul (2 * L + C))
  suffices h : u t x ≤ 0 from sub_nonpos.mp h
  apply ge_of_tendsto hinit
  filter_upwards [pos, initial, (gt_mem_nhds ht.1).filter_mono nhdsWithin_le_nhds]
    with a ha hi (hat : a < t)
  obtain ⟨hc, hb⟩ := regular a t ha hat ht.2
  obtain ⟨K, htest⟩ := contact a t ha hat ht.2
  have hpow : Tendsto (fun δ => (1 - δ * K) ^ n) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_mul, sub_zero, one_pow] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hid.mul_const K)).pow n)
  have hgap := (hpow.mul_const (Real.exp (C / 2))).eventually
    (lt_mem_nhds (show C₁ < 1 * Real.exp (C / 2) by simpa only [one_mul] using hC))
  have hremove : Tendsto (fun δ => u t x + δ * ℓ x) (𝓝[>] 0) (𝓝 (u t x)) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds (x := u t x)).add (hid.mul_const (ℓ x))
  apply le_of_tendsto hremove
  filter_upwards [pos, htest, hgap, hpow.eventually (lt_mem_nhds zero_lt_one)]
    with δ hδ hdet hg hp
  obtain ⟨s, hs, y, hm⟩ := pole_max hat hδ hc hb hl hk x
  have hsa : s = a := by
    by_contra hne
    have has : a < s := lt_of_le_of_ne hs.1 (Ne.symm hne)
    have hd : HasDerivAt (fun r => u r y + δ * ℓ y) (V s y - (2 * P y + C)) s := by
      have dv := hF y s ⟨ha.trans has, hs.2.trans_lt ht.2⟩
      have hd' := ((dv.sub_const (U y)).sub
        ((hasDerivAt_id' s).const_mul (2 * P y + C))).add_const (δ * ℓ y)
      rw [mul_one] at hd'
      exact hd'
    have htime := left_max_derivative has hd
      (fun r hr => hm r ⟨hr.1, hr.2.trans hs.2⟩ y)
    have he : Real.exp (C / 2) ≤ Real.exp (V s y / 2 - P y) :=
      Real.exp_le_exp.mpr (by linarith only [htime])
    exact (not_le.mpr hg) ((mul_le_mul_of_nonneg_left he hp.le).trans
      (hdet s ⟨has, hs.2⟩ y (hm s hs)))
  subst s
  have hsl : (2 * L + C) * a ≤ (2 * P y + C) * a :=
    mul_le_mul_of_nonneg_right (by linarith only [hP y]) ha.le
  apply (hm t (right_mem_Icc.mpr hat.le) x).trans
  dsimp only [u]
  linarith only [hi y, hsl, mul_nonpos_of_nonneg_of_nonpos hδ.le (hn y)]

/-- Start with the proper-time second derivative comparisons, the uniform
initial trace, and the spatial contact estimate. The result is the fixed
finite measure needed in the proof of outgoing graph centers. -/
theorem outgoing_domination_of_contact [MeasurableSpace G]
    (μ : ℝ → Measure G) (Ωplus Ωminus : Measure G) [IsFiniteMeasure Ωminus]
    (n : ℕ) (T C C₁ L : ℝ) (hT : 0 < T) (U P ℓ : G → ℝ)
    (F V W : ℝ → G → ℝ) (ε : ℝ → ℝ)
    (hC : C₁ < Real.exp (C / 2)) (hP : ∀ x, L ≤ P x)
    (hl : Continuous ℓ) (hn : ∀ x, ℓ x ≤ 0) (hk : ∀ R, IsCompact {y | R ≤ ℓ y})
    (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (initial : ∀ᶠ a in 𝓝[>] 0, ∀ x, |F a x - U x| ≤ ε a)
    (hF : ∀ x t, t ∈ Ioo 0 T → HasDerivAt (fun s => F s x) (V t x) t)
    (hV : ∀ x t, t ∈ Ioo 0 T → HasDerivAt (fun s => V s x) (W t x) t)
    (time : ∀ x t, t ∈ Ioo 0 T → ∀ a ∈ Ioo 0 t, W t x ≤ 2 * (n : ℝ) / (t - a))
    (hratio : Ωminus = Ωplus.withDensity (fun x => ENNReal.ofReal (Real.exp (P x))))
    (scalar : ∀ᶠ t in 𝓝[>] 0, μ t = Ωplus.withDensity
      (fun x => ENNReal.ofReal (Real.exp (V t x / 2) / (n.factorial : ℝ)))) :
    let u := fun s x => F s x - U x - (2 * P x + C) * s
    (∀ a t, 0 < a → a < t → t < T →
      ContinuousOn (fun p : ℝ × G => u p.1 p.2) (Icc a t ×ˢ univ) ∧
      ∃ M : ℝ, ∀ s ∈ Icc a t, ∀ x, u s x ≤ M) →
    (∀ a t, 0 < a → a < t → t < T → ∃ K : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ s ∈ Ioc a t, ∀ y, (∀ z, u s z + δ * ℓ z ≤ u s y + δ * ℓ y) →
        (1 - δ * K) ^ n * Real.exp (V s y / 2 - P y) ≤ C₁) →
    let ν := ENNReal.ofReal (Real.exp (C / 2 + n) / (n.factorial : ℝ)) • Ωminus
    IsFiniteMeasure ν ∧ ∀ᶠ t in 𝓝[>] 0, μ t ≤ ν := by
  intro u regular contact
  have pos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have barrier := outgoing_upper_barrier n T C C₁ L U P ℓ F V ε hC hP hl hn hk hε
    (initial.mono fun _ ha x => (le_abs_self _).trans (ha x)) hF regular contact
  refine outgoing_volume_domination μ Ωplus Ωminus n T C hT U P F V W hratio ?_ hF hV ?_ ?_ scalar
  · intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hε
    filter_upwards [initial] with a ha
    rw [Real.norm_eq_abs]
    exact ha x
  · intro x t ht
    have hid : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have lim : Tendsto (fun a => 2 * (n : ℝ) / (t - a)) (𝓝[>] 0) (𝓝 (2 * (n : ℝ) / t)) := by
      have hd' := (tendsto_const_nhds (x := 2 * (n : ℝ))).div
        ((tendsto_const_nhds (x := t)).sub hid) (sub_ne_zero.mpr ht.1.ne')
      rw [sub_zero] at hd'
      exact hd'
    apply ge_of_tendsto lim
    filter_upwards [pos, (gt_mem_nhds ht.1).filter_mono nhdsWithin_le_nhds] with a ha hat
    exact time x t ht a ⟨ha, hat⟩
  filter_upwards [pos, (gt_mem_nhds hT).filter_mono nhdsWithin_le_nhds] with t ht htT
  exact barrier t ⟨ht, htT⟩

end MMPCheck.Projective

import TwoRadius.Sturm
import Mathlib.Analysis.Calculus.Deriv.Inv

open Set Filter Topology

namespace TwoRadius

/-- Data for comparison against e=f-2. The zero is simple on the principal interval. -/
structure ComparisonField (w e : ℝ → ℝ) (sf : ℝ) : Prop where
  positive : ∀ s, 0 < s → 0 < w s
  continuous : Continuous e
  diff : ∀ s, 0 < s → DifferentiableAt ℝ e s
  root_pos : 0 < sf
  root : e sf = 0
  slope : 0 < deriv e sf
  left : ∀ s, 0 ≤ s → s < sf → e s < 0
  right : ∀ s, sf < s → 0 < e s

/-- A positive forcing term is only required where the barrier will be used.
The value and initial flux matter on the side where e is negative. -/
theorem positiveBarrier {w e y S : ℝ → ℝ} {k sf : ℝ}
    (m : ComparisonField w e sf) (hk : 0 ≤ k)
    (hy : Continuous y) (hd : ∀ s, 0 < s → DifferentiableAt ℝ y s)
    (hf : ContinuousOn (wronskian w e y) (Ici k))
    (hflux : ∀ s, k < s → HasDerivAt (wronskian w e y) (w s * e s * S s) s)
    (hS : ∀ s, k < s → 0 < S s)
    (hin : k < sf → 0 ≤ y k ∧ wronskian w e y k ≤ 0)
    (hout : Tendsto (wronskian w e y) atTop (𝓝 0))
    (htail : ∀ᶠ s in atTop, 0 < y s) : ∀ s, k < s → 0 < y s := by
  let F := wronskian w e y
  have rightInc {l r : ℝ} (hl : k ≤ l) (hlf : sf ≤ l) :
      StrictMonoOn F (Icc l r) := by
    apply increasingOnSegment (hf.mono (fun _ hx => hl.trans hx.1))
    intro t ht
    rw [(hflux t (hl.trans_lt ht.1)).deriv]
    exact mul_pos (mul_pos (m.positive t (hk.trans_lt (hl.trans_lt ht.1)))
        (m.right t (hlf.trans_lt ht.1))) (hS t (hl.trans_lt ht.1))
  have rightSign {s : ℝ} (hs : k ≤ s) (hsf : sf ≤ s) : F s < 0 := by
    have hs' : s < s+1 := by linarith
    have hlt : F s < F (s+1) :=
      rightInc hs hsf (left_mem_Icc.mpr hs'.le) (right_mem_Icc.mpr hs'.le) hs'
    apply hlt.trans_le
    apply ge_of_tendsto hout
    filter_upwards [eventually_ge_atTop (s+1)] with t ht
    exact (rightInc (r := t) hs hsf).monotoneOn ⟨hs'.le,ht⟩
      (right_mem_Icc.mpr (hs'.le.trans ht)) ht
  have leftSign {s : ℝ} (hs : k < s) (hsf : s < sf) : F s < 0 := by
    have inc : StrictMonoOn (fun t => -F t) (Icc k s) := by
      apply increasingOnSegment
      · exact (hf.mono Icc_subset_Ici_self).neg
      · intro t ht
        rw [show deriv (fun t => -F t) t = -(w t * e t * S t) from
          (hflux t ht.1).neg.deriv]
        exact neg_pos.mpr (mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (m.positive t (hk.trans_lt ht.1))
            (m.left t (hk.trans ht.1.le) (ht.2.trans hsf))) (hS t ht.1))
    have h := inc (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs
    have h₀ : F k ≤ 0 := (hin (hs.trans hsf)).2
    dsimp only at h
    linarith
  have dec {l r : ℝ} (hl : k ≤ l) (hne : ∀ t ∈ Icc l r, e t ≠ 0)
      (hneg : ∀ t ∈ Ioo l r, F t < 0) :
      StrictAntiOn (fun t => y t / e t) (Icc l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (hy.continuousOn.div m.continuous.continuousOn hne)
    rw [interior_Icc]
    intro t ht
    have ht₀ := hk.trans_lt (hl.trans_lt ht.1)
    have hne' := hne t ⟨ht.1.le,ht.2.le⟩
    rw [((hd t ht₀).hasDerivAt.div (m.diff t ht₀).hasDerivAt hne').deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero hne')
    have h := hneg t ht
    change e t * (w t * deriv y t) - y t * (w t * deriv e t) < 0 at h
    by_contra! hc
    nlinarith only [h, mul_nonneg (m.positive t ht₀).le hc]
  intro s hs
  rcases lt_trichotomy s sf with h | rfl | h
  · have hne : ∀ t ∈ Icc k s, e t ≠ 0 := fun t ht =>
      (m.left t (hk.trans ht.1) (ht.2.trans_lt h)).ne
    have hh := dec le_rfl hne (fun _ ht => leftSign ht.1 (ht.2.trans h))
      (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs
    have h₀ := div_nonpos_of_nonneg_of_nonpos (hin (hs.trans h)).1 (m.left k hk (hs.trans h)).le
    have he := m.left s (hk.trans hs.le) h
    by_contra! hn
    have hnon : 0 ≤ y s / e s := by
      rw [div_eq_mul_inv]
      exact mul_nonneg_of_nonpos_of_nonpos hn (inv_nonpos.mpr he.le)
    linarith
  · have hh := rightSign hs.le (le_refl s)
    change e s * _ - y s * (w s * deriv e s) < 0 at hh
    rw [m.root, zero_mul, zero_sub, neg_lt_zero] at hh
    exact pos_of_mul_pos_left hh (mul_nonneg (m.positive s m.root_pos).le m.slope.le)
  · obtain ⟨T,hT⟩ := eventually_atTop.1 htail
    let b := max T (s+1)
    have hb : s < b := lt_of_lt_of_le (by linarith : s < s+1) (le_max_right ..)
    have hne : ∀ t ∈ Icc s b, e t ≠ 0 := fun t ht => (m.right t (h.trans_le ht.1)).ne'
    have hh := dec hs.le hne (fun _ ht => rightSign (hs.le.trans ht.1.le) (h.le.trans ht.1.le))
      (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb
    have hbpos := div_pos (hT b (le_max_left ..)) (m.right b (h.trans hb))
    exact pos_of_mul_pos_left (by simpa only [div_eq_mul_inv] using hbpos.trans hh)
      (inv_nonneg.mpr (m.right s h).le)

end TwoRadius

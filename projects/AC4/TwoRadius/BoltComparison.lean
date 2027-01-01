import TwoRadius.BoltCalculus

open Set Filter Topology
namespace TwoRadius

/-- Comparison with the signed linear function s-m when the radial weight
vanishes at the left endpoint. The coefficient in W' has the sign of s-m.
The endpoint s=0 may itself be the first zero of the negative excursion. -/
theorem bolt_nodal_comparison {w F K : ℝ → ℝ} {m : ℝ}
    (hw : ∀ s, 0<s → 0<w s) (w0 : w 0=0)
    (hF : Continuous F) (F0 : F 0=0) (hd : ∀ s, 0<s → DifferentiableAt ℝ F s)
    (tail : ∀ᶠ t in atTop, 0<F t)
    (W : ℝ → ℝ) (hW : ∀ s, W s=(s-m)*(w s*deriv F s)-w s*F s)
    (wc : ContinuousOn W (Ici 0)) (endW : Tendsto W atTop (𝓝 0))
    (wd : ∀ s, 0<s → deriv W s=w s*K s*F s)
    (kl : ∀ s, 0<s → s<m → K s<0) (kr : ∀ s, m<s → 0<s → 0<K s)
    {t : ℝ} (ht : 0<t) : 0≤F t := by
  by_contra! hn
  obtain ⟨l,r,R,hl,hlt,htr,hrR,Fl,Fr,FR,neg,pos⟩ := crossingIntervals hF ht.le F0.ge hn tail
  have hR := ht.trans_le (htr.le.trans hrR)
  have hr := ht.trans htr
  by_cases hRm : m≤R
  · have hWR : 0 ≤ W R := by
      rw [hW,FR,mul_zero,sub_zero]
      exact mul_nonneg (sub_nonneg.mpr hRm) (mul_nonneg (hw R hR).le (deriv_nonneg_right (hd R hR) FR pos))
    have inc {j : ℝ} : StrictMonoOn W (Icc R j) := by
      apply increasingOnSegment (wc.mono (fun _ hz => hR.le.trans hz.1))
      intro a ha
      rw [wd a (hR.trans ha.1)]
      exact mul_pos (mul_pos (hw a (hR.trans ha.1)) (kr a (hRm.trans_lt ha.1) (hR.trans ha.1))) (pos a ha.1)
    have h1 : R<R+1 := by linarith
    have h2 := inc (left_mem_Icc.mpr h1.le) (right_mem_Icc.mpr h1.le) h1
    have h3 : W (R+1) ≤ 0 := by
      apply ge_of_tendsto endW
      filter_upwards [eventually_ge_atTop (R+1)] with j hj
      exact (inc (j := j)).monotoneOn ⟨h1.le,hj⟩ (right_mem_Icc.mpr (h1.le.trans hj)) hj
    linarith
  · have hrm := hrR.trans_lt (lt_of_not_ge hRm)
    have hlr := hlt.trans htr
    have inc : StrictMonoOn W (Icc l r) := by
      apply increasingOnSegment (wc.mono (fun _ hz => hl.trans hz.1))
      intro a ha
      rw [wd a (hl.trans_lt ha.1)]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (hw a (hl.trans_lt ha.1))
        (kl a (hl.trans_lt ha.1) (ha.2.trans hrm))) (neg a ha)
    have wl : 0≤W l := by
      rw [hW,Fl,mul_zero,sub_zero]
      rcases hl.eq_or_lt with h | hp
      · rw [← h,w0,zero_mul,mul_zero]
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hlr.trans hrm).le)
          (mul_nonpos_of_nonneg_of_nonpos (hw l hp).le (deriv_nonpos_right hlr (hd l hp) Fl neg))
    have wr : W r≤0 := by
      rw [hW,Fr,mul_zero,sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hrm.le)
        (mul_nonneg (hw r hr).le (deriv_nonneg_left hlr (hd r hr) Fr neg))
    exact (inc (left_mem_Icc.mpr hlr.le) (right_mem_Icc.mpr hlr.le) hlr).not_ge (wr.trans wl)

end TwoRadius

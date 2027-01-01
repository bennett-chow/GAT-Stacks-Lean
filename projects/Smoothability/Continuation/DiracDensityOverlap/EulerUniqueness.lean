import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-! Uniqueness for a scalar Euler equation relative to a nonvanishing solution. -/

open Set

/-- Two continuous solutions of the same scalar Euler equation agree from their value at
the singular endpoint, provided the comparison solution never vanishes. No regularity of
the coefficient at zero or derivative at either endpoint is required. -/
theorem eqOn_Icc_of_mul_deriv_eq {f g c : ℝ → ℝ} {b : ℝ}
    (hf : ContinuousOn f (Icc 0 b)) (hg : ContinuousOn g (Icc 0 b))
    (hfd : DifferentiableOn ℝ f (Ioo 0 b)) (hgd : DifferentiableOn ℝ g (Ioo 0 b))
    (hgn : ∀ t ∈ Icc 0 b, g t ≠ 0)
    (hfe : ∀ t ∈ Ioo 0 b, t * deriv f t = c t * f t)
    (hge : ∀ t ∈ Ioo 0 b, t * deriv g t = c t * g t)
    (hzero : f 0 = g 0) : EqOn f g (Icc 0 b) := by
  let q : ℝ → ℝ := fun t => f t / g t
  have hq : ContinuousOn q (Icc 0 b) := hf.div hg hgn
  have hqd (t : ℝ) (ht : t ∈ Ioo 0 b) : HasDerivAt q 0 t := by
    have hft := (hfd t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hgt := (hgd t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hnum : deriv f t * g t - f t * deriv g t = 0 := by
      apply mul_left_cancel₀ (ne_of_gt ht.1)
      calc
        t * (deriv f t * g t - f t * deriv g t) =
            (t * deriv f t) * g t - f t * (t * deriv g t) := by ring
        _ = t * 0 := by rw [hfe t ht, hge t ht]; ring
    simpa only [q, hnum, zero_div, Pi.div_apply] using!
      hft.hasDerivAt.div hgt.hasDerivAt (hgn t ⟨ht.1.le, ht.2.le⟩)
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · simpa only [← h] using hzero
  · have hsub : Icc (0 : ℝ) t ⊆ Icc 0 b := fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
    obtain ⟨u, _, hu⟩ := exists_hasDerivAt_eq_slope q (fun _ => 0) h (hq.mono hsub)
      (fun u hu => hqd u ⟨hu.1, hu.2.trans_le ht.2⟩)
    have heq : q t = q 0 := by
      have hz : q t - q 0 = 0 :=
        (div_eq_zero_iff.mp hu.symm).resolve_right (sub_ne_zero.mpr h.ne')
      exact sub_eq_zero.mp hz
    have hqzero : q 0 = 1 := by
      dsimp only [q]
      rw [hzero, div_self (hgn 0 ⟨le_rfl, ht.1.trans ht.2⟩)]
    exact (div_eq_one_iff_eq (hgn t ht)).mp (heq.trans hqzero)

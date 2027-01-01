/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-! # Parabolic comparison with a proper spatial upper barrier

The spatial hypothesis is a contact inequality. It can therefore be
verified with smooth upper supports of a nonsmooth proper function, even
when the maximizing point is in its cut locus.
-/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace BryantBlueprint.SphericalEnd

/-- The left derivative of a maximum on a time interval is nonnegative,
including a possible maximizing time at the right endpoint. -/
private theorem nonneg_deriv_of_closed_interval_max {a b t : ℝ} {v : ℝ → ℝ} {d : ℝ}
    (ht : t ∈ Ioc a b) (h : IsMaxOn v (Icc a b) t) (hd : HasDerivWithinAt v d (Icc a b) t) :
    0 ≤ d := by
  have hdir : a - t ∈ posTangentConeAt (Icc a b) t := by
    apply sub_mem_posTangentConeAt_of_segment_subset
    rw [segment_symm,segment_eq_Icc ht.1.le]
    exact Icc_subset_Icc_right ht.2
  have h' := h.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt hdir
  change (a - t) * d ≤ 0 at h'
  exact nonneg_of_mul_nonpos_right h' (sub_neg.mpr ht.1)

/-- A bounded-above subsolution with nonpositive initial data remains
nonpositive. A smooth upper supporting function can be chosen separately at
each contact point when proving the spatial inequality. -/
theorem parabolic_nonpos_of_positive_proper_contact {X : Type*} [TopologicalSpace X]
    {a b : ℝ} (χ : X → ℝ) (hχ : Continuous χ) (hχpos : ∀ x, 1 ≤ χ x)
    (hproper : ∀ R : ℝ, IsCompact {x | χ x ≤ R}) (K : ℝ) (hK : 0 ≤ K)
    (w dw : ℝ → X → ℝ)
    (hw : ContinuousOn (fun z : ℝ × X => w z.1 z.2) (Icc a b ×ˢ univ))
    (hbd : ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, w t x ≤ B)
    (hder : ∀ t ∈ Ioc a b, ∀ x, HasDerivWithinAt (fun s => w s x) (dw t x) (Icc a b) t)
    (hinit : ∀ x, w a x ≤ 0)
    (hsp : ∀ t ∈ Ioc a b, ∀ x, 0 < w t x → ∀ c : ℝ, 0 < c →
      IsLocalMax (fun y => w t y - c * χ y) x →
      dw t x ≤ c * K * χ x) : ∀ t ∈ Icc a b, ∀ x, w t x ≤ 0 := by
  intro t ht x
  by_contra! hpos
  obtain ⟨B,hB⟩ := hbd
  let k := K + 1
  have hk : 0 < k := by dsimp [k]; linarith
  let h := fun s : ℝ => Real.exp (k * (s - a))
  have he (r : ℝ) : 0 < h r := Real.exp_pos _
  have hle (r : ℝ) (hr : r ∈ Icc a b) : 1 ≤ h r :=
    Real.one_le_exp (mul_nonneg hk.le (sub_nonneg.mpr hr.1))
  let ε := w t x / (2 * h t * χ x)
  have hxpos (y : X) : 0 < χ y := zero_lt_one.trans_le (hχpos y)
  have hε : 0 < ε := div_pos hpos (mul_pos (mul_pos (by norm_num) (he t)) (hxpos x))
  let V := fun (s : ℝ) (y : X) => w s y - ε * h s * χ y
  have hv : 0 < V t x := by
    dsimp [V,ε]
    field_simp [ne_of_gt (he t),(hxpos x).ne']
    linarith
  let D := {y | χ y ≤ B / ε}
  have hout (r : ℝ) (hr : r ∈ Icc a b) (y : X) (hy : y ∉ D) : V r y ≤ 0 := by
    have hnot : B / ε < χ y := lt_of_not_ge hy
    have hb := (div_lt_iff₀ hε).mp hnot
    have hlow := mul_le_mul_of_nonneg_right (hle r hr)
      (mul_nonneg hε.le (hxpos y).le)
    dsimp [V]
    linarith only [hB r hr y,hb,hlow]
  have hxD : x ∈ D := by by_contra hn; exact hv.not_ge (hout t ht x hn)
  have hVc : ContinuousOn (fun z : ℝ × X => V z.1 z.2) (Icc a b ×ˢ D) := by
    have hc : Continuous h := Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub
      continuous_const))
    exact (hw.mono (prod_mono Subset.rfl (subset_univ D))).sub
      (continuous_const.mul (hc.comp continuous_fst) |>.mul (hχ.comp continuous_snd)).continuousOn
  obtain ⟨⟨r,y⟩,⟨hr,hy⟩,hm⟩ := (isCompact_Icc.prod (hproper (B / ε))).exists_isMaxOn
    (show (Icc a b ×ˢ D).Nonempty from ⟨(t,x),ht,hxD⟩) hVc
  have hpeak := hv.trans_le (hm (show (t,x) ∈ Icc a b ×ˢ D from ⟨ht,hxD⟩))
  change 0 < V r y at hpeak
  have hglobal (s : ℝ) (hs : s ∈ Icc a b) (z : X) : V s z ≤ V r y := by
    by_cases hz : z ∈ D
    · exact hm (show (s,z) ∈ Icc a b ×ˢ D from ⟨hs,hz⟩)
    · exact (hout s hs z hz).trans hpeak.le
  have hleft : a < r := by
    apply lt_of_le_of_ne hr.1
    intro eqr
    change a = r at eqr
    subst r
    exact hpeak.not_ge (sub_nonpos.mpr ((hinit y).trans
      (mul_pos (mul_pos hε (he a)) (hxpos y)).le))
  have htmax : IsMaxOn (fun s => V s y) (Icc a b) r := fun _ hs => hglobal _ hs y
  have hsmax : IsLocalMax (fun z => V r z) y := Eventually.of_forall (hglobal r hr)
  have hd := (((hasDerivAt_id r).sub_const a).const_mul k).exp
  have hdv := (hder r ⟨hleft,hr.2⟩ y).sub ((hd.const_mul ε).mul_const (χ y)).hasDerivWithinAt
  have ht' := nonneg_deriv_of_closed_interval_max ⟨hleft,hr.2⟩ htmax hdv
  have hwy : 0 < w r y := by
    change 0 < w r y - ε * h r * χ y at hpeak
    linarith only [hpeak,mul_pos (mul_pos hε (he r)) (hxpos y)]
  have hspa := hsp r ⟨hleft,hr.2⟩ y hwy _ (mul_pos hε (he r)) hsmax
  change 0 ≤ dw r y - ε * (h r * (k * 1)) * χ y at ht'
  have hstrict := mul_pos (mul_pos hε (he r)) (hxpos y)
  dsimp only [k] at ht'
  linarith only [ht',hspa,hstrict]

/-- A bounded-above subsolution with nonpositive initial data remains
nonpositive. A smooth upper supporting function can be chosen separately at
each contact point when proving the spatial inequality. -/
theorem parabolic_nonpos_of_proper_contact {X : Type*} [TopologicalSpace X]
    {a b : ℝ} (χ : X → ℝ) (hχ : Continuous χ) (hχpos : ∀ x, 1 ≤ χ x)
    (hproper : ∀ R : ℝ, IsCompact {x | χ x ≤ R}) (K : ℝ) (hK : 0 ≤ K)
    (w dw : ℝ → X → ℝ)
    (hw : ContinuousOn (fun z : ℝ × X => w z.1 z.2) (Icc a b ×ˢ univ))
    (hbd : ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, w t x ≤ B)
    (hder : ∀ t ∈ Ioc a b, ∀ x, HasDerivWithinAt (fun s => w s x) (dw t x) (Icc a b) t)
    (hinit : ∀ x, w a x ≤ 0)
    (hsp : ∀ t ∈ Ioc a b, ∀ x, ∀ c : ℝ, 0 < c → IsLocalMax (fun y => w t y - c * χ y) x →
      dw t x ≤ c * K * χ x) : ∀ t ∈ Icc a b, ∀ x, w t x ≤ 0 :=
  parabolic_nonpos_of_positive_proper_contact χ hχ hχpos hproper K hK w dw hw hbd hder hinit
    (fun t ht x _ => hsp t ht x)

end BryantBlueprint.SphericalEnd

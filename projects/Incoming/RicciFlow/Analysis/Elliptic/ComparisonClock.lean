/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Backward quotients on an affine change of time -/

open Set Filter
open scoped Topology

namespace Real

/-- Time read by the comparison solution. The start stays fixed. -/
noncomputable def comparisonTime (a c t : ℝ) := a + (t - a) / c

variable {a c r t : ℝ}

/-- The amplitude c cancels the change of time exactly, even for
unequal successive steps. -/
theorem comparisonTime_increment (a : ℝ) (hc : 0 < c) (hr : r < t)
    {f g : ℝ → ℝ}
    (hd : ∀ u ∈ Icc (comparisonTime a c r) (comparisonTime a c t), HasDerivAt f (g u) u) :
    ∃ u ∈ Ioo (comparisonTime a c r) (comparisonTime a c t),
      c * (f (comparisonTime a c t) - f (comparisonTime a c r)) = (t - r) * g u := by
  have len : comparisonTime a c t - comparisonTime a c r = (t - r) / c := by
    unfold comparisonTime
    ring
  have lt : comparisonTime a c r < comparisonTime a c t :=
    sub_pos.mp (len.symm ▸ div_pos (sub_pos.mpr hr) hc)
  obtain ⟨u, hu, eq⟩ := exists_hasDerivAt_eq_slope f g lt
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Ioo_subset_Icc_self hz))
  refine ⟨u, hu, ?_⟩
  rw [eq, len]
  have htr := sub_pos.mpr hr
  field_simp

end Real

variable {X : Type*} [TopologicalSpace X]

/-- On a compact space-time patch, small time translations give one
error bound for all spatial points. No metric on X is required. -/
theorem ContinuousOn.uniform_time_translation {B : ℝ} {f : ℝ × X → ℝ}
    (hf : ContinuousOn f (Ioo 0 B ×ˢ univ)) {K : Set X} (hk : IsCompact K)
    {l b ε : ℝ} (hl : 0 < l) (hb : b < B) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc l b, ∀ x ∈ K, ∀ s : ℝ, |s - t| < δ →
      |f (s,x) - f (t,x)| < ε := by
  have all : ∀ᶠ h : ℝ in 𝓝 0, ∀ z ∈ Icc l b ×ˢ K,
      |f (z.1 + h, z.2) - f z| < ε := by
    apply (isCompact_Icc.prod hk).eventually_forall_of_forall_eventually
    intro z hz
    have cont : ContinuousAt f z := hf.continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨⟨hl.trans_le hz.1.1, hz.1.2.trans_lt hb⟩, mem_univ _⟩)
    let g : ℝ × ℝ × X → ℝ × X := fun p => (p.2.1 + p.1, p.2.2)
    have cg : Continuous g := by unfold g; fun_prop
    have e : g (0,z) = z := by simp [g]
    have h₁ : ContinuousAt (f ∘ g) (0,z) :=
      (show ContinuousAt f (g (0,z)) by rwa [e]).comp cg.continuousAt
    have h₂ : ContinuousAt (f ∘ Prod.snd : ℝ × ℝ × X → ℝ) (0,z) :=
      cont.comp continuous_snd.continuousAt
    apply (h₁.sub h₂).abs.eventually (gt_mem_nhds _)
    simpa [Function.comp_apply, e]
  obtain ⟨δ, hd, hδ⟩ := Metric.eventually_nhds_iff.mp all
  refine ⟨δ, hd, fun t ht x hx s hs => ?_⟩
  simpa only [add_sub_cancel] using hδ (show dist (s - t) 0 < δ by simpa [Real.dist_eq])
    (t,x) ⟨ht,hx⟩

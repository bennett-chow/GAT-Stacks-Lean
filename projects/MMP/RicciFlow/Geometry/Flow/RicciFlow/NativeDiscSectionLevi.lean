/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAvoidCancellation

/-! # The exact Levi form of a normalized section logarithm -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

/-- A single holomorphic numerator cancels the extra curvature.
The degree rescales the remaining curvature exactly. -/
def nativeDiscSectionLeviContract : Prop :=
  ∀ {E β : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype β]
    (F : E → ℂ) (Z : β → E → ℂ) (x : E) (q : E → ℝ) (C : ℝ) (N : ℕ),
    0 < C → 0 < N → ContDiffAt ℂ ∞ F x → (∀ k, ContDiffAt ℂ ∞ (Z k) x) →
    let t := fun y => ∑ k, ‖Z k y‖ ^ 2
    0 < t x → 0 < q x → (∀ᶠ y in 𝓝 x, q y = ‖F y‖ ^ 2 / (C * t y ^ N)) →
    let H := fun y => 1 - (1 / (N : ℝ)) * Real.log (q y)
    ContDiffAt ℝ ∞ H x ∧ ∀ w, 0 ≤ nativeDiscLevi H x w ∧
      nativeDiscLevi H x w = nativeDiscLevi (Real.log ∘ t) x w

private lemma single_log_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E → ℂ) (x : E) (hf : ContDiffAt ℂ ∞ F x) (hx : F x ≠ 0) :
    let s := fun y => ‖F y‖ ^ 2
    ContDiffAt ℝ 2 (Real.log ∘ s) x ∧ ∀ w, nativeDiscLevi (Real.log ∘ s) x w = 0 := by
  intro s
  let u := Real.log ∘ s
  have h (G : E → ℂ) (hg : ContDiffAt ℂ ∞ G x) (hn : G x ≠ 0) :
      ContDiffAt ℝ 2 (fun y => Real.log (‖G y‖ ^ 2)) x ∧
        ∀ w, 0 ≤ nativeDiscLevi (fun y => Real.log (‖G y‖ ^ 2)) x w := by
    simpa only [Fintype.sum_unique] using native_disc_log_sum (fun _ : Unit => G) x
      (fun _ => hg.of_le (by simp)) ⟨(), hn⟩
  obtain ⟨hu, hp⟩ := h F hf hx
  have he : (fun y => Real.log (‖(F y)⁻¹‖ ^ 2)) = (fun y => u y + (-2) * u y + 0) := by
    ext y
    simp only [u, s, Function.comp_apply, norm_inv, inv_pow, Real.log_inv]
    ring
  refine ⟨hu, ?_⟩
  intro w
  have hl := (h (fun y => (F y)⁻¹) (hf.inv hx) (inv_ne_zero hx)).2 w
  rw [he, (native_disc_affine_levi u u x (-2) 0 hu hu).2 w] at hl
  have h₀ : 0 ≤ nativeDiscLevi u x w := hp w
  change nativeDiscLevi u x w = 0
  linarith only [hl, h₀]

/-- Apply positivity in both directions for the scalar
numerator, then cancel the denominator degree. -/
theorem native_disc_section_levi : nativeDiscSectionLeviContract := by
  intro E β _ _ _ F Z x q C N hC hn hf hz t ht hq he H
  let s := fun y => ‖F y‖ ^ 2
  have hx : F x ≠ 0 := by
    intro h
    rw [he.self_of_nhds] at hq
    simp [h] at hq
  have hs : ContDiffAt ℝ ∞ s x := (hf.restrict_scalars ℝ).norm_sq ℂ
  have ht' : ContDiffAt ℝ ∞ t x :=
    ContDiffAt.sum fun k _ => ((hz k).restrict_scalars ℝ).norm_sq ℂ
  have hd : ContDiffAt ℝ ∞ q x := (hs.div (contDiffAt_const.mul (ht'.pow N))
    (mul_pos hC (pow_pos ht N)).ne').congr_of_eventuallyEq he
  refine ⟨contDiffAt_const.sub (contDiffAt_const.mul (hd.log hq.ne')), ?_⟩
  have hne : ∃ k, Z k x ≠ 0 := by
    by_contra! h
    simp [t, h] at ht
  obtain ⟨hu, hp⟩ := native_disc_log_sum Z x (fun k => (hz k).of_le (by simp)) hne
  obtain ⟨hv, hzero⟩ := single_log_zero F x hf hx
  have hloc : ∀ᶠ y in 𝓝 x, 0 < s y ∧ 0 < t y ∧ q y = s y / (C * t y ^ N) := by
    filter_upwards [he, hs.continuousAt.eventually
      (Ioi_mem_nhds (show 0 < s x from pow_pos (norm_pos_iff.mpr hx) 2)),
      ht'.continuousAt.eventually (Ioi_mem_nhds ht)] with y hy h₁ h₂
    exact ⟨h₁, h₂, hy⟩
  let B := fun y => 1 / (N : ℝ) * Real.log (q y)
  obtain ⟨hb, hlev⟩ := native_disc_log_ratio s t q x C (1 / (N : ℝ)) N hC hv hu hloc
  have hH : H = (fun y => B y + (-2) * B y + 1) := by
    ext y
    unfold H B
    ring
  have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  intro w
  have h₁ : nativeDiscLevi B x w = -nativeDiscLevi (Real.log ∘ t) x w := by
    rw [hlev w, hzero w, zero_sub, mul_neg, ← mul_assoc, div_mul_cancel₀ _ hn', one_mul]
  have h₂ : nativeDiscLevi H x w = nativeDiscLevi (Real.log ∘ t) x w := by
    rw [hH, (native_disc_affine_levi B B x (-2) 1 hb hb).2 w, h₁]
    ring
  exact ⟨(hp w).trans_eq h₂.symm, h₂⟩

end DifferentialGeometry.PDE.RicciFlow
end

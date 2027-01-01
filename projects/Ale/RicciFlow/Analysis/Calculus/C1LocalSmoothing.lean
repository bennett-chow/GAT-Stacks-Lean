/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Convolution.LocalC1Approximation

/-! # Local smoothing with a fixed compact cutoff

Replacing a C1 map by a smooth approximation where a cutoff is one preserves
all previously smooth points and the original map off the cutoff support.
Both the value and actual derivative errors are uniformly controlled on the
open domain. This is the local replacement step, before manifold patching.
-/

noncomputable section
open Set Filter Function
open scoped Topology ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Smooth a C1 map where a compact smooth cutoff is identically one, while
retaining its values off the support and every previously smooth point. -/
theorem ContDiffOn.exists_C1_local_smoothing
    {f : E → F} {U : Set E} (hf : ContDiffOn ℝ 1 f U) (hU : IsOpen U)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiffOn ℝ 1 g U ∧ EqOn g f (tsupport χ)ᶜ ∧
      (∀ x ∈ U, ‖g x - f x‖ < ε ∧ ‖fderiv ℝ g x - fderiv ℝ f x‖ < ε) ∧
      (∀ x, ContDiffAt ℝ ∞ f x → ContDiffAt ℝ ∞ g x) ∧
      ContDiffOn ℝ ∞ g (interior {x | χ x = 1}) := by
  obtain ⟨A, hA⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hχ.continuous_fderiv (by simp))
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hχ.continuous
  have hA0 : 0 ≤ A := (norm_nonneg (fderiv ℝ χ 0)).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg (χ 0)).trans (hB 0)
  let δ := ε / (A + B + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδeq : (A + B + 1) * δ = ε := by
    dsimp [δ]
    exact mul_div_cancel₀ ε (by linarith : A + B + 1 ≠ 0)
  obtain ⟨u, hu, _, hnear⟩ := hf.exists_contDiff_C1_approx_on_compact hU hc hs hδ
  let g : E → F := fun x => f x + χ x • (u x - f x)
  have heq (x : E) (hx : x ∉ tsupport χ) : g =ᶠ[𝓝 x] f := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    dsimp [g]
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, add_zero]
  refine ⟨g, hf.add ((hχ.of_le (by simp)).contDiffOn.smul
    ((hu.of_le (by simp)).contDiffOn.sub hf)),
    (fun x hx => (heq x hx).eq_of_nhds), ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxs : x ∈ tsupport χ
    · obtain ⟨hv, hd⟩ := hnear x hxs
      have hfd := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      have hud := hu.differentiable (by simp) x
      have hχd := hχ.differentiable (by simp) x
      have hdg : fderiv ℝ g x - fderiv ℝ f x =
          χ x • (fderiv ℝ u x - fderiv ℝ f x) +
            (fderiv ℝ χ x).smulRight (u x - f x) := by
        change fderiv ℝ (f + χ • (u - f)) x - fderiv ℝ f x = _
        rw [fderiv_add hfd (hχd.smul (hud.sub hfd)),
          fderiv_smul hχd (hud.sub hfd), fderiv_sub hud hfd]
        abel
      constructor
      · have hb : ‖χ x‖ * ‖u x - f x‖ ≤ B * δ :=
          mul_le_mul (hB x) hv.le (norm_nonneg _) hB0
        change ‖f x + χ x • (u x - f x) - f x‖ < ε
        rw [add_sub_cancel_left, norm_smul]
        nlinarith
      · rw [hdg]
        have hb : ‖χ x‖ * ‖fderiv ℝ u x - fderiv ℝ f x‖ ≤ B * δ :=
          mul_le_mul (hB x) hd.le (norm_nonneg _) hB0
        have ha : ‖fderiv ℝ χ x‖ * ‖u x - f x‖ ≤ A * δ :=
          mul_le_mul (hA x) hv.le (norm_nonneg _) hA0
        have hn := norm_add_le (χ x • (fderiv ℝ u x - fderiv ℝ f x))
          ((fderiv ℝ χ x).smulRight (u x - f x))
        rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply] at hn
        nlinarith
    · simpa only [(heq x hxs).eq_of_nhds, (heq x hxs).fderiv_eq, sub_self, norm_zero]
        using And.intro hε hε
  · intro x hx
    exact hx.add (hχ.contDiffAt.smul (hu.contDiffAt.sub hx))
  · intro x hx
    apply (hu.contDiffAt (x := x)).contDiffWithinAt.congr_of_eventuallyEq_of_mem
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hyχ : χ y = 1 := interior_subset (s := {z : E | χ z = 1}) hy
      change f y + χ y • (u y - f y) = u y
      rw [hyχ, one_smul, add_sub_cancel]
    · exact hx

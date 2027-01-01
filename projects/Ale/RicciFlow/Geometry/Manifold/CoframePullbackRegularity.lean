/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeVectorField

/-! # Regularity of the actual coframe pullback in source coordinates -/

noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {P Q E F H M ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]

set_option backward.isDefEq.respectTransparency false in
/-- Actual smooth realization charts make the pullback of the coframe by
any smooth parameter map smooth, without a prior trivialization-dependent
regularity assumption on the coframe. -/
theorem contDiffOn_coframe_pullback
    (c : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (hcover : ∀ y : M, ∃ i, y ∈ (c i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ y : M, TangentSpace I y →L[ℝ] E)
    (hc : ∀ i, ∀ y ∈ (c i).source,
      (theta (c i y)).comp (mfderiv I 𝓘(ℝ, Q) (c i) y) = omega y)
    {f : P → M} {U : Set P} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, P) I ∞ f U) :
    ContDiffOn ℝ ∞ (fun x => ((omega (f x)).comp (mfderiv 𝓘(ℝ, P) I f x) : P →L[ℝ] E)) U := by
  intro x hx
  obtain ⟨i, hi⟩ := hcover (f x)
  let V := U ∩ f ⁻¹' (c i).source
  have hV : IsOpen V := hf.continuousOn.isOpen_inter_preimage hU (c i).open_source
  have hxV : x ∈ V := ⟨hx, hi⟩
  have hcf : ContDiffOn ℝ ∞ ((c i) ∘ f) V := contMDiffOn_iff_contDiffOn.mp
    ((c i).contMDiffOn.comp (hf.mono inter_subset_left) (fun _ hy => hy.2))
  have hpull (y : P) (hy : y ∈ V) :
      (theta ((c i) (f y))).comp (fderiv ℝ ((c i) ∘ f) y) =
        (omega (f y)).comp (mfderiv 𝓘(ℝ, P) I f y) := by
    have hd := mfderiv_comp y
      (((c i).contMDiffOn.contMDiffAt ((c i).open_source.mem_nhds hy.2)).mdifferentiableAt
        (by simp)) ((hf.contMDiffAt (hU.mem_nhds hy.1)).mdifferentiableAt (by simp))
    have hd' : fderiv ℝ ((c i) ∘ f) y =
        (mfderiv I 𝓘(ℝ, Q) (c i) (f y)).comp (mfderiv 𝓘(ℝ, P) I f y) := by
      simpa only [mfderiv_eq_fderiv] using! hd
    rw [hd', ← ContinuousLinearMap.comp_assoc, hc i (f y) hy.2]
  have hlocal : ContDiffAt ℝ ∞
      (fun y => (theta ((c i) (f y))).comp (fderiv ℝ ((c i) ∘ f) y)) x :=
    ((htheta.comp_contDiffOn hcf).clm_comp
      (hcf.fderiv_of_isOpen hV (m := ∞) (by simp))).contDiffAt (hV.mem_nhds hxV)
  have he : (fun y => ((omega (f y)).comp (mfderiv 𝓘(ℝ, P) I f y) : P →L[ℝ] E)) =ᶠ[𝓝 x]
      (fun y => (theta ((c i) (f y))).comp (fderiv ℝ ((c i) ∘ f) y)) := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact (hpull y hy).symm
  exact (hlocal.congr_of_eventuallyEq he).contDiffWithinAt

end LocalCoframe

/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Geometry.Manifold.Algebra.Structures


/-!
# Smooth zero extension from support containment

The extension is the actual set indicator, not an arbitrary smooth extension.
-/
noncomputable section
open Set Function
open scoped Manifold ContDiff

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A locally smooth function whose zero extension has support inside the
smoothness region extends smoothly by zero. -/
theorem ContMDiffOn.contMDiff_indicator_of_tsupport_subset
    {f : M → F} {U : Set M} {k : ℕ∞ω} (hf : ContMDiffOn I 𝓘(ℝ, F) k f U)
    (hU : IsOpen U) (hs : tsupport (U.indicator f) ⊆ U) :
    ContMDiff I 𝓘(ℝ, F) k (U.indicator f) := by
  have hin : ContMDiffOn I 𝓘(ℝ, F) k (U.indicator f) U := by
    apply hf.congr
    intro x hx
    exact indicator_of_mem hx f
  have hout : ContMDiffOn I 𝓘(ℝ, F) k (U.indicator f) (tsupport (U.indicator f))ᶜ := by
    apply (contMDiffOn_const (c := (0 : F))).congr
    intro x hx
    exact image_eq_zero_of_notMem_tsupport hx
  apply contMDiff_of_contMDiffOn_union_of_isOpen hin hout _ hU
    (isOpen_compl_iff.mpr (isClosed_tsupport _))
  rw [eq_univ_iff_forall]
  intro x
  by_cases hx : x ∈ tsupport (U.indicator f)
  · exact Or.inl (hs hx)
  · exact Or.inr hx

end

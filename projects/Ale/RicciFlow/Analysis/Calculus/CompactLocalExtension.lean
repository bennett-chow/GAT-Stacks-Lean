/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Compactly supported extension near a compact subset of an open domain

A smooth cutoff extends a locally Cn map without imposing any regularity on
its arbitrary values outside the given open domain. The extension agrees on
a neighborhood of the compact set, retaining all derivatives there.
-/

noncomputable section
open Set Filter Function
open scoped Topology ContDiff Manifold
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A Cn map on an open set has a global compactly supported Cn extension
agreeing on a neighborhood of any prescribed compact subset. -/
theorem ContDiffOn.exists_compactSupport_extension_near
    {n : ℕ∞} {f : E → F} {U K : Set E} (hf : ContDiffOn ℝ n f U)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ g : E → F, ContDiff ℝ n g ∧ HasCompactSupport g ∧
      tsupport g ⊆ U ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχone, hχzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E) hK.isClosed hKL (n := n)
  have hχL : tsupport (χ : E → ℝ) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro x hx
    by_contra hxL
    exact hx (hχzero x hxL)
  have hχc : HasCompactSupport (χ : E → ℝ) :=
    hL.of_isClosed_subset isClosed_closure hχL
  let g : E → F := fun x => χ x • f x
  have hg : ContDiff ℝ n g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport (χ : E → ℝ)
    · exact χ.contMDiff.contDiff.contDiffAt.smul
        (hf.contDiffAt (hU.mem_nhds (hLU (hχL hx))))
    · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      change χ y • f y = 0
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  refine ⟨g, hg, hχc.smul_right, (tsupport_smul_subset_left χ f).trans (hχL.trans hLU), ?_⟩
  intro x hx
  filter_upwards [(mem_nhdsSet_iff_forall.mp hχone) x hx] with y hy
  change χ y • f y = f y
  rw [hy, one_smul]

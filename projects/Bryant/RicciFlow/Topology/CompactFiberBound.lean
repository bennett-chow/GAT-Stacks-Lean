/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-!
# Uniform relative-neighborhood bounds for compact time sets and compact fibers
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology
/-- A continuous family over a compact spatial fiber is uniformly bounded near a compact
subset of its (possibly non-open) time domain. -/
theorem ContinuousOn.exists_uniform_bound_near_compact_times {M : Type*}
    [TopologicalSpace M] [CompactSpace M]
    {I K : Set ℝ} {F : ℝ × M → ℝ} (hF : ContinuousOn F (I ×ˢ univ))
    (hK : IsCompact K) (hKI : K ⊆ I) :
    ∃ δ > 0, ∃ C : ℝ, ∀ t ∈ K, ∀ s ∈ I, |s-t| ≤ δ → ∀ y, F (s,y) ≤ C := by
  have hcompact : IsCompact (K ×ˢ (univ : Set M)) := hK.prod isCompact_univ
  have hb := (hcompact.image_of_continuousOn (hF.mono (prod_mono hKI Subset.rfl))).bddAbove
  obtain ⟨B,hB⟩ := hb
  let G : I × M → ℝ := fun z => F (z.1.val,z.2)
  have hG : Continuous G := hF.comp_continuous
    (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)
    (fun z => ⟨z.1.property,mem_univ _⟩)
  let U : Set I := {t | ∀ y, G (t,y) < B+1}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have he : ∀ᶠ s in 𝓝 t, ∀ y ∈ (univ : Set M), G (s,y) < B+1 :=
      isCompact_univ.eventually_forall_of_forall_eventually (fun y _ =>
        (hG.continuousAt.eventually (gt_mem_nhds (ht y))))
    exact he.mono (fun s hs y => hs y (mem_univ _))
  obtain ⟨V,hV,hVU⟩ := isOpen_induced_iff.mp hU
  have hKV : K ⊆ V := by
    intro t ht
    have hu : (⟨t,hKI ht⟩ : I) ∈ U := by
      intro y
      have hb' : F (t,y) ≤ B := hB (mem_image_of_mem F ⟨ht,mem_univ _⟩)
      dsimp [G]
      linarith
    have hv : (⟨t,hKI ht⟩ : I) ∈ Subtype.val ⁻¹' V := by rw [hVU]; exact hu
    exact hv
  obtain ⟨δ,hδ,hδV⟩ := hK.exists_cthickening_subset_open hV hKV
  refine ⟨δ,hδ,B+1,?_⟩
  intro t ht s hs hst y
  have hsv : s ∈ V := hδV (Metric.mem_cthickening_of_dist_le s t δ K ht
    (by simpa [Real.dist_eq] using hst))
  have hsu : (⟨s,hs⟩ : I) ∈ U := by rw [← hVU]; exact hsv
  exact (hsu y).le

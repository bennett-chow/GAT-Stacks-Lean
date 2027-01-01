/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.CompactDiffeomorphPerturbation
import RicciFlow.Analysis.Calculus.C1LocalSmoothing

/-! # Local smoothing which preserves a partial diffeomorphism

A compact smooth cutoff inside the source prescribes the smoothing region.
The replacement is the composition of the original partial C1 diffeomorphism
with a global C1 target diffeomorphism. It fixes the complement of the compact
image and preserves every previously smooth point in the source.
-/

noncomputable section
open Set Filter Function Manifold
open scoped Topology ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Smooth a partial C1 diffeomorphism on the interior of a cutoff plateau,
using an actual global C1 diffeomorphism of the target. Previously smooth
points are retained, and the target correction fixes the complement of the
actual compact image of the cutoff support. -/
theorem PartialDiffeomorph.exists_C1_local_smoothing
    (e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E 1)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ e.source) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      EqOn d id (e '' tsupport χ)ᶜ ∧
      (∀ x ∈ e.source, ‖d (e x) - e x‖ < ε) ∧
      (∀ x ∈ e.source, ContDiffAt ℝ ∞ e x → ContDiffAt ℝ ∞ (d ∘ e) x) ∧
      ContDiffOn ℝ ∞ (d ∘ e) (interior {x | χ x = 1}) := by
  obtain ⟨δ, hδ, htol⟩ := e.exists_compact_perturbation_tolerance hc hs
  obtain ⟨g, hg, heq, hnear, hpres, hsmooth⟩ :=
    e.contMDiffOn.contDiffOn.exists_C1_local_smoothing e.open_source hχ hc hs (lt_min hδ hε)
  obtain ⟨d, hd, hfix⟩ := htol g hg (heq.mono (sdiff_subset_compl _ _))
    (fun x hx => ((hnear x (hs hx)).2).trans_le (min_le_left _ _))
  have hlocal (x : E) (hx : x ∈ e.source) : d ∘ e =ᶠ[𝓝 x] g := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact hd y hy
  refine ⟨d, hfix, ?_, ?_, ?_⟩
  · intro x hx
    rw [hd x hx]
    exact ((hnear x hx).1).trans_le (min_le_right _ _)
  · intro x hx hxs
    exact (hpres x hxs).congr_of_eventuallyEq (hlocal x hx)
  · intro x hx
    have hxχ : χ x = 1 := interior_subset (s := {z : E | χ z = 1}) hx
    have hxK : x ∈ tsupport χ := subset_closure (by
      change χ x ≠ 0
      rw [hxχ]
      exact one_ne_zero)
    exact ((hsmooth.contDiffAt (isOpen_interior.mem_nhds hx)).congr_of_eventuallyEq
      (hlocal x (hs hxK))).contDiffWithinAt

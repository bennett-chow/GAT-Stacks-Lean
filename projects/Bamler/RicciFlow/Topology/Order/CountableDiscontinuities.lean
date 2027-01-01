/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.Real.Lemmas
/-! # Discontinuities on arbitrary subsets of the real line
The inherited topology on a subset need not be its order topology. Extend the function
arbitrarily outside the subset and use the within-set monotonicity theorem.
-/
open Set

/-- A monotone real-valued function on any real subset has at most countably many
points of discontinuity for the inherited topology. -/
theorem Monotone.countable_not_continuousAt_subtype_real {I : Set ℝ} {f : I → ℝ}
    (hf : Monotone f) : {t | ¬ ContinuousAt f t}.Countable := by
  classical
  let g : ℝ → ℝ := fun t => if h : t ∈ I then f ⟨t, h⟩ else 0
  have hg : MonotoneOn g I := by
    intro s hs t ht hst
    simpa only [g, dite_eq_left hs, dite_eq_left ht] using
      hf (show (⟨s, hs⟩ : I) ≤ ⟨t, ht⟩ from hst)
  have hres : I.domRestrict g = f := by
    funext t
    simp [g]
  have hc := hg.countable_not_continuousWithinAt
  apply (hc.preimage Subtype.val_injective).mono
  intro t ht
  change (t : ℝ) ∈ I ∧ ¬ ContinuousWithinAt g I t
  refine ⟨t.property, ?_⟩
  intro h
  apply ht
  have h' := (continuousWithinAt_iff_continuousAt_domRestrict g t.property).mp h
  simpa only [hres] using h'

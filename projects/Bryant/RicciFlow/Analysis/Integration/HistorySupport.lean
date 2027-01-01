/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Support

/-!
# Support of actual nonnegative finite histories

A positive finite integral has an actual positive-forcing witness strictly before
its terminal time. If positive forcing lies in a set retained forward along the
actual history paths, every nonzero accumulated history ends in that set.
Taking closures gives topological support control. Current forcing need not stay
nonzero after the witness, and its support is not asserted to contain the history.

The paths and both endpoints are actual functions. No continuity in the endpoint
label, common anchor, flow existence, or geometric retention theorem is assumed
implicitly. The support conclusions need no openness of the retained set.
-/

noncomputable section
open Set MeasureTheory Filter Topology

namespace intervalIntegral

/-- For nonnegative continuous forcing, a positive finite history is equivalent
to a positive forcing value at an interior time. Degenerate intervals are included. -/
theorem integral_pos_iff_exists_pos_of_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hn : ∀ t ∈ Icc a b, 0 ≤ f t) :
    (0 < ∫ t in a..b, f t) ↔ ∃ t ∈ Ioo a b, 0 < f t := by
  constructor
  · intro hi
    by_contra! h
    have hle : (∫ t in a..b, f t) ≤ 0 := by
      rw [integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonpos measurableSet_Ioo h
    exact (not_lt_of_ge hle) hi
  · rintro ⟨t, ht, hft⟩
    exact integral_pos (ht.1.trans ht.2) hf
      (fun s hs => hn s (Ioc_subset_Icc_self hs))
      ⟨t, Ioo_subset_Icc_self ht, hft⟩

section Paths

variable {X : Type*} {c : X → ℝ → X} {a b : X → ℝ} {F : X → ℝ} {P : Set X}
  (hab : ∀ x, a x ≤ b x)
  (hcont : ∀ x, ContinuousOn (fun t => F (c x t)) (Icc (a x) (b x)))
  (hn : ∀ x t, t ∈ Icc (a x) (b x) → 0 ≤ F (c x t))
  (hend : ∀ x, c x (b x) = x)
  (hforcing : ∀ z, 0 < F z → z ∈ P)
  (hretain : ∀ x s t, a x ≤ s → s ≤ t → t ≤ b x → c x s ∈ P → c x t ∈ P)

include hab hcont hn hend hforcing hretain

/-- An actual positive-forcing witness, followed along a forward-retained path,
places every nonzero accumulated history in the retained set. -/
theorem support_integral_along_paths_subset :
    Function.support (fun x => ∫ t in a x..b x, F (c x t)) ⊆ P := by
  intro x hx
  have hpos : 0 < ∫ t in a x..b x, F (c x t) :=
    lt_of_le_of_ne (integral_nonneg (hab x) (hn x)) (Ne.symm hx)
  obtain ⟨s, hs, hFs⟩ :=
    (integral_pos_iff_exists_pos_of_nonneg (hab x) (hcont x) (hn x)).mp hpos
  have hterminal := hretain x s (b x) hs.1.le hs.2.le le_rfl (hforcing _ hFs)
  rwa [hend x] at hterminal

/-- The topological support is controlled by the closure of the retained region,
without confusing accumulated history with the current forcing. -/
theorem tsupport_integral_along_paths_subset [TopologicalSpace X] :
    tsupport (fun x => ∫ t in a x..b x, F (c x t)) ⊆ closure P :=
  closure_mono (support_integral_along_paths_subset hab hcont hn hend hforcing hretain)

/-- Outside the closure of the retained region, the actual history vanishes on
an open neighborhood. This conclusion does not require any regularity of the paths
as functions of their terminal labels. -/
theorem integral_along_paths_eventually_zero [TopologicalSpace X] {x : X}
    (hx : x ∉ closure P) :
    (fun y => ∫ t in a y..b y, F (c y t)) =ᶠ[𝓝 x] 0 := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
  change (∫ t in a y..b y, F (c y t)) = 0
  by_contra hne
  exact hy (subset_closure
    (support_integral_along_paths_subset hab hcont hn hend hforcing hretain hne))

end Paths

end intervalIntegral

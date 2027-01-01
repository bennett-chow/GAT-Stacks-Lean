/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Order.Compact

/-! # A one-sided maximum test for convexity on a closed interval

A violation of convexity gives a tilted function with a maximum
strictly above both endpoint values. Its leftmost maximizer cannot
share its value with points immediately to its left.
-/

open Set Filter
open scoped Topology

namespace Real

variable {a b : ℝ} {f : ℝ → ℝ}

/-- If every interior local maximum has equally high neighbors
to the left in every neighborhood, the endpoints control the interval. -/
theorem endpoints_of_left_contacts (cf : Continuous f)
    (touch : ∀ t ∈ Ioo a b, IsLocalMax f t →
      ∀ S ∈ 𝓝 t, ∃ w ∈ S, w < t ∧ f w = f t)
    {x : ℝ} (hx : x ∈ Icc a b) : f x ≤ max (f a) (f b) := by
  by_contra! gap
  obtain ⟨p, hp, best⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ cf.continuousOn
  have compact : IsCompact (Icc a b ∩ {z | f z = f p}) :=
    isCompact_Icc.inter_right (isClosed_eq cf continuous_const)
  obtain ⟨t, ⟨ht, et⟩, least⟩ := compact.exists_isLeast ⟨p, hp, rfl⟩
  change f t = f p at et
  have ex : f x ≤ f t := (best hx).trans_eq et.symm
  have low : f a < f t := (le_max_left _ _).trans_lt (gap.trans_le ex)
  have high : f b < f t := (le_max_right _ _).trans_lt (gap.trans_le ex)
  have inside : t ∈ Ioo a b :=
    ⟨lt_of_le_of_ne ht.1 (fun h => low.ne (congrArg f h)),
      lt_of_le_of_ne ht.2 (fun h => high.ne (congrArg f h.symm))⟩
  have hmax : IsMaxOn f (Icc a b) t := fun _ hz => (best hz).trans_eq et.symm
  have nh := Icc_mem_nhds inside.1 inside.2
  obtain ⟨w, hw, lt, eq⟩ := touch t inside (hmax.isLocalMax nh) (Icc a b) nh
  exact lt.not_ge (least ⟨hw, eq.trans et⟩)

/-- Apply the endpoint test after subtracting every linear slope.
The submean argument is needed only at interior points, even when
one or both endpoints are on the boundary of the strip. -/
theorem convexOn_of_left_contacts (cf : Continuous f)
    (touch : ∀ k t : ℝ, t ∈ Ioo a b → IsLocalMax (fun y => f y - k * y) t →
      ∀ S ∈ 𝓝 t, ∃ w ∈ S, w < t ∧ f w - k * w = f t - k * t) :
    ConvexOn ℝ (Icc a b) f := by
  refine convexOn_of_slope_mono_adjacent (convex_Icc a b) ?_
  intro x y z hx hz xy yz
  by_contra! gap
  obtain ⟨k, right, left⟩ := exists_between gap
  have h := endpoints_of_left_contacts (f := fun s => f s - k * s)
    (a := x) (b := z) (by fun_prop)
    (fun t ht => touch k t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hz.2⟩) ⟨xy.le, yz.le⟩
  have r := (div_lt_iff₀ (sub_pos.mpr yz)).mp right
  have l := (lt_div_iff₀ (sub_pos.mpr xy)).mp left
  exact (not_lt_of_ge h) (max_lt (by linarith) (by linarith))

end Real

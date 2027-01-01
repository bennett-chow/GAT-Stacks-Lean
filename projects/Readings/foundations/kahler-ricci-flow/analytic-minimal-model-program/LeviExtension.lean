/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.LeviTests
import Mathlib.Geometry.Manifold.SmoothApprox

/-! # Global tests from smooth potentials on a chart

The complex directional second derivative depends only on the germ.
Keep the actual potential on a neighborhood of a compact test.
-/

open Filter Set
open scoped Topology ContDiff

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Replacing a potential off a neighborhood does not change either
real second derivative in the Levi form. -/
theorem leviTest_congr {f g : E × ℝ × ℝ → ℝ} {p : E × ℝ × ℝ}
    (h : f =ᶠ[𝓝 p] g) (J : E → E) (v : E) (a d : ℝ) :
    leviTest J f v a d p.1 p.2.1 p.2.2 = leviTest J g v a d p.1 p.2.1 p.2.2 := by
  have line (u : E) (s t : ℝ) :
      (fun r : ℝ => f (p.1 + r • u, p.2.1 + r * s, p.2.2 + r * t)) =ᶠ[𝓝 0]
      (fun r : ℝ => g (p.1 + r • u, p.2.1 + r * s, p.2.2 + r * t)) := by
    have hc : Continuous (fun r : ℝ => (p.1 + r • u, p.2.1 + r * s, p.2.2 + r * t)) :=
      by fun_prop
    exact h.comp_tendsto (by simpa using hc.tendsto 0 : Tendsto
      (fun r : ℝ => (p.1 + r • u, p.2.1 + r * s, p.2.2 + r * t)) (𝓝 0) (𝓝 p))
  unfold leviTest
  rw [(line v a d).deriv.deriv_eq, (line (J v) (-d) a).deriv.deriv_eq]

/-- A continuous potential smooth on an open chart can be replaced by
a globally smooth function agreeing near a prescribed compact subset. -/
theorem exists_smooth_near_compact [FiniteDimensional ℝ E] {U K : Set E} {f : E → ℝ}
    (hf : Continuous f) (hs : ContDiffOn ℝ ∞ f U) (ho : IsOpen U)
    (hk : IsCompact K) (sub : K ⊆ U) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨V, hv, hkv, hvu⟩ := hk.exists_isOpen_closure_subset
    (ho.mem_nhdsSet.mpr sub)
  obtain ⟨g, hg, -, eq, -⟩ := hf.exists_contDiff_approx_and_eqOn ⊤ continuous_const
    (fun _ => one_pos) isClosed_closure (ho.mem_nhdsSet.mpr hvu) hs
  refine ⟨g, hg, fun x hx => ?_⟩
  filter_upwards [hv.mem_nhds (hkv hx)] with y hy using eq (subset_closure hy)

end Real

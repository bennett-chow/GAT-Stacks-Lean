/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ChartCutoffTime
import RicciFlow.Geometry.Flow.RicciFlow.ChartCutoffExamples

/-!
# The time-independent chart cutoff on the static flat circle

The static flat circle `staticCircle t = (ℝ/ℤ, dθ²)` is a smooth Ricci flow
(`isRicciFlowOn_staticCircle`) whose curvature and all its covariant derivatives vanish
(dimension one). So every hypothesis of `exists_flowCutoff_of_curvature_bound` holds on the slab
`[0, 1]` at scale `r = 2`, with `A = 1` and the Shi-shaped hypothesis (H4) holding with `C₁ = 0`.
At this scale the circle is collapsed: the centre `0` has at least two lifts of norm `< 2` under
the framed exponential map at the reference time (`two_le_fiberCount_staticCircle`).

**The scale `r = 2` is degenerate for the cutoff** (R-AIR4 AD-2): every point lies within `1/2`
of `0`, so the plateau `B(0, 1/2)` is the circle minus the antipode and `w ≡ 1`. The scale
`r = 4/5` (with `A = 2`, so that `1 ≤ A r²`) combines collapse (`N_0(6/5) ≥ 2`) with a
non-constant cutoff: plateau `B(0, 1/5)`, support in `B(0, 2/5)`, and the antipode at distance
`1/2` (that lower distance bound is not formalized).

## Main results

- `exists_flowCutoff_staticCircle`: the collapse `2 ≤ N_0(2)` together with a smooth
  time-independent cutoff on the circle with `|∇w|_{g s} ≤ C/2` and `|Δ_{g s} w| ≤ C/2²` at every
  time `s ∈ [0, 1]` (degenerate: `w ≡ 1`).
- `exists_flowCutoff_staticCircle_four_fifths`: the same at `r = 4/5`, `A = 2`, with the collapse
  `2 ≤ N_0(6/5)` and a non-constant cutoff.
-/

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace RicciFlow.Geometry.ChartCutoff.Examples

open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open Bamler.StdParabolic.StaticCircle

/-- **The time-independent chart cutoff on the collapsed static flat circle** (non-vacuity of
CP-G2b). On the slab `[0, 1]` at scale `r = 2` the circle is collapsed (`N_0(2) ≥ 2`), and the
flow cutoff exists with gradient and Laplacian bounds at every time of the slab. Degenerate
(R-AIR4 AD-2): at `r = 2` the plateau `B(0, 1/2)` is dense, so `w ≡ 1`; see
`exists_flowCutoff_staticCircle_four_fifths`. -/
theorem exists_flowCutoff_staticCircle :
    2 ≤ fiberCount (staticCircle 1) 0 0 2 ∧
    ∃ C : ℝ, 0 < C ∧ ∃ w : AddCircle (1 : ℝ) → ℝ,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, riemannianEDistOf (staticCircle 1) 0 y < ENNReal.ofReal (2 / 4) → w y = 1) ∧
      tsupport w ⊆ {y | riemannianEDistOf (staticCircle 1) 0 y < ENNReal.ofReal (2 / 2)} ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y,
        Real.sqrt ((staticCircle s).inner y (gradientFun (staticCircle s) w y)
          (gradientFun (staticCircle s) w y)) ≤ C / 2 ∧
        |laplacian (Geometry.Connection.LeviCivita (staticCircle s)) (staticCircle s) w y| ≤
          C / 2 ^ 2 := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  refine ⟨two_le_fiberCount_staticCircle 1, ?_⟩
  obtain ⟨C, hC, hcut⟩ := exists_flowCutoff_of_curvature_bound ℝ 1 0
  obtain ⟨hcpt, -⟩ := staticCircle_hypotheses 1 (0 : AddCircle (1 : ℝ)) (r := 2)
  obtain ⟨w, hw, h01, h1, hsupp, hder⟩ := hcut (AddCircle (1 : ℝ)) staticCircle
    isRicciFlowOn_staticCircle (t₁ := 0) (t₂ := 1) (r := 2) 0 one_pos (subset_univ _) two_pos
    (by norm_num) hcpt
    (fun s _ y _ => by
      rw [curvDerivNorm_staticCircle]
      positivity)
    (fun s _ y _ => by
      rw [curvDerivNorm_eq_zero_of_finrank_le_one _ (by simp) 1 y]
      positivity)
  exact ⟨C, hC, w, hw, h01, h1, hsupp, fun s hs y => ⟨(hder s hs y).1, (hder s hs y).2.1⟩⟩

/-- **The time-independent chart cutoff on the collapsed static flat circle at `r = 4/5`**
(non-vacuity of CP-G2b; R-AIR4 AD-2). On the slab `[0, 1]` with `A = 2` (`1 ≤ 2 (4/5)²`) and
`C₁ = 0`, the circle is collapsed (`N_0(6/5) ≥ 2`), and the flow cutoff exists with `w = 1` on
`B(0, 1/5)`, `tsupport w ⊆ B(0, 2/5)` and gradient and Laplacian bounds at every time of the
slab. The cutoff is not constant (the antipode is at distance `1/2 > 2/5`; not formalized). -/
theorem exists_flowCutoff_staticCircle_four_fifths :
    2 ≤ fiberCount (staticCircle 1) 0 0 (6 / 5) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ w : AddCircle (1 : ℝ) → ℝ,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, riemannianEDistOf (staticCircle 1) 0 y < ENNReal.ofReal (1 / 5) → w y = 1) ∧
      tsupport w ⊆ {y | riemannianEDistOf (staticCircle 1) 0 y < ENNReal.ofReal (2 / 5)} ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y,
        Real.sqrt ((staticCircle s).inner y (gradientFun (staticCircle s) w y)
          (gradientFun (staticCircle s) w y)) ≤ C / (4 / 5) ∧
        |laplacian (Geometry.Connection.LeviCivita (staticCircle s)) (staticCircle s) w y| ≤
          C / (4 / 5) ^ 2 := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  refine ⟨two_le_fiberCount_staticCircle_six_fifths 1, ?_⟩
  obtain ⟨C, hC, hcut⟩ := exists_flowCutoff_of_curvature_bound ℝ 2 0
  obtain ⟨hcpt, -⟩ := staticCircle_hypotheses 1 (0 : AddCircle (1 : ℝ)) (r := 4 / 5)
  obtain ⟨w, hw, h01, h1, hsupp, hder⟩ := hcut (AddCircle (1 : ℝ)) staticCircle
    isRicciFlowOn_staticCircle (t₁ := 0) (t₂ := 1) (r := 4 / 5) 0 one_pos (subset_univ _)
    (by norm_num) (by norm_num) hcpt
    (fun s _ y _ => by
      rw [curvDerivNorm_staticCircle]
      positivity)
    (fun s _ y _ => by
      rw [curvDerivNorm_eq_zero_of_finrank_le_one _ (by simp) 1 y]
      positivity)
  have e1 : (4 / 5 : ℝ) / 4 = 1 / 5 := by norm_num
  have e2 : (4 / 5 : ℝ) / 2 = 2 / 5 := by norm_num
  rw [e1] at h1
  rw [e2] at hsupp
  exact ⟨C, hC, w, hw, h01, h1, hsupp, fun s hs y => ⟨(hder s hs y).1, (hder s hs y).2.1⟩⟩

end RicciFlow.Geometry.ChartCutoff.Examples

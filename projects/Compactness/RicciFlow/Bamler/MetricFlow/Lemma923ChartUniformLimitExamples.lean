/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformLimit
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceExamples
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceZeroDimExamples

/-!
# Non-vacuity of UC0, the uniform compact limit ball of chart flows

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Definition 9.20 and Lemma 9.23. UC0 of the L7-W plan (`Lemma923ChartUniformLimit`) is applied,
with every hypothesis discharged, to constant sequences of chart flows with the bounds of
Definition 9.20, in both branches of its proof:

- `flatLine_exists_chartFlowLimit_twoSided_exists_room`: **dimension `1`**, the IC-95 branch, on
  the constant sequence of the static flat line (`SmoothConvergence.Examples.flatLine`,
  `flatLine_bounds`). The local flow limit, which has the new ball radius `4 √L r`, has the
  compact limit ball of radius `1/4` at the base time. It is also fed to the uniform room of the
  realization constructor (`ChartFlowLimit.exists_room`, the input of UC1), which is generic in
  the ball radius.
- `pointFlow_exists_chartFlowLimit_twoSided_all`: **dimension `0`**, the static-point branch, on
  the constant sequence of the point (`SmoothConvergence.ZeroDimExamples.pointFlow`,
  `pointFlow_bounds`, `volume_zero_pos`).

Labels: P. No C, no K.
-/

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.UniformLimitExamples

open SmoothConvergence.Examples SmoothConvergence.ZeroDimExamples

/-- **UC0 for the static flat line, and the uniform room.** For `α > 0` with the bounds of
Definition 9.20 for the flat line at scale `1`, the constant sequence of the flat line has a
local flow limit `L` with capture radius `r₂/8` and ball radius `4 √L` (`L = distortion 1`) whose
closed limit ball of radius `1/4` at the base time is compact. The same `L` gives the uniform room
of `ChartFlowLimit.exists_room`: a neighbourhood `M'` of the centre, `ρ₀ > 0` and `N` such that,
for `k ≥ N`, at every time `w ∈ [-1, 1]` and about the image of every point of the closure of
`M'`, the chart ball of radius `3ρ₀` lies in the image of the limit domain. -/
theorem flatLine_exists_chartFlowLimit_twoSided_exists_room {α : ℝ} (hα : 0 < α)
    (hb : flatLine.Bounds 1 α) :
    ∃ L : ChartFlowLimit (fun _ : ℕ => flatLine) one_pos (terminalRadius 1 1 / 8)
        (4 * (Real.sqrt (distortion 1) * 1)),
      IsCompact (riemannianClosedBallOf (L.limit 0)
        (⟨L.center, L.center_mem⟩ : L.domain) (1 / 4)) ∧
      ∃ space : Set L.domain, (⟨L.center, L.center_mem⟩ : L.domain) ∈ space ∧
        IsCompact (closure space) ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ N : ℕ, ∀ k ≥ N,
          ∀ w ∈ Icc (-1 : ℝ) 1, ∀ p ∈ closure space,
            riemannianBallOf (flatLine.metric w) (L.domainMap k p : EuclideanSpace ℝ (Fin 1))
              (3 * ρ₀) ⊆ range (fun q => (L.domainMap k q : EuclideanSpace ℝ (Fin 1))) := by
  obtain ⟨L, -, hball, -, -⟩ :=
    exists_chartFlowLimit_twoSided (fun _ => flatLine) one_pos hα fun _ => hb
  obtain ⟨space, -, hsc, hcs, ρ₀, hρ₀, -, N, hroom⟩ :=
    ChartFlowLimit.exists_room (fun _ => hb) L (by have := terminalRadius_pos 1 one_pos; positivity)
  refine ⟨L, hball, space, hcs, hsc, ρ₀, hρ₀, N, fun k hk w hw p hp => ?_⟩
  have hwin : Icc (flatLine.time - 1 ^ 2) (flatLine.time + 1 ^ 2) = Icc (-1) 1 := by norm_num
  rw [← hwin] at hw
  exact (hroom k hk w hw p hp).trans inter_subset_left

/-- **UC0 for the point.** The constant sequence of the point `ℝ⁰` (with the bounds of
Definition 9.20 at scale `1`, `pointFlow_bounds`) has a local flow limit with capture radius
`r₂/8` and ball radius `4 √L` whose closed limit ball of radius `1/4` at the base time is
compact (the static-point branch of `exists_chartFlowLimit_twoSided_all`). -/
theorem pointFlow_exists_chartFlowLimit_twoSided_all :
    ∃ L : ChartFlowLimit (fun _ : ℕ => pointFlow) one_pos (terminalRadius 0 1 / 8)
        (4 * (Real.sqrt (distortion 0) * 1)),
      IsCompact (riemannianClosedBallOf (L.limit 0)
        (⟨L.center, L.center_mem⟩ : L.domain) (1 / 4)) := by
  obtain ⟨L, -, hball, -, -⟩ := exists_chartFlowLimit_twoSided_all (fun _ => pointFlow) one_pos
    volume_zero_pos fun _ => pointFlow_bounds
  exact ⟨L, hball⟩

end Bamler.MetricFlow.SmoothConvergence.UniformLimitExamples

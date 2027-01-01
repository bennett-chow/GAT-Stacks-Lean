/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitTwoSidedStatic
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapterVolume
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesCompactExamples

/-!
# Non-vacuity of the base-time stage of `P′`

The static base-time stage `exists_baseTime_stage` (the first part of the pointed limit `P′` in the
proof of Bamler's Theorem 9.24, in the one-stage form of scout S-PP) applied, with every hypothesis
discharged, to the constant sequence of the static flat circle `(ℝ/ℤ, dθ²)`
(`Bamler.StdParabolic.StaticCircle.staticCircle`): backward room `[-1, 0]`, `D = 1`, `C = 0`,
`c = vol B(0, 1) > 0`, capture radius `1/2` and image radius `3/4`.

- `staticCircle_volume_ball_one`: the ball `B(0, 1)` of the circle has positive finite volume.
- `staticCircle_exists_baseTime_capture`: a subsequence, a limit manifold, a relatively compact
  set `V` and maps whose images of `V` contain the closed `1/2`-ball about `0` at time `0`.
-/

open Set Filter TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open Bamler.StdParabolic.StaticCircle
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter.TwoSidedStaticExamples

/-- The ball of radius `1` about `0` of the static flat circle at time `0` has positive and finite
volume. -/
theorem staticCircle_volume_ball_one :
    0 < riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) (staticCircle 0)
        (riemannianBallOf (staticCircle 0) 0 1) ∧
      riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) (staticCircle 0)
        (riemannianBallOf (staticCircle 0) 0 1) ≠ ⊤ := by
  have := riemannianVolumeMeasure_isOpenPosMeasure (staticCircle 0)
  have := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (staticCircle 0)
  refine ⟨(isOpen_riemannianBallOf (staticCircle 0) 0 1).measure_pos _ ⟨0, ?_⟩,
    measure_ne_top _ _⟩
  change riemannianEDistOf (staticCircle 0) 0 0 < ENNReal.ofReal 1
  rw [riemannianEDistOf_self]
  exact ENNReal.ofReal_pos.2 one_pos

/-- **The base-time stage applies to the static flat circle.** For the constant sequence of the
static flat circle, `exists_baseTime_stage` (backward room `[-1, 0]`, `D = 1`, `C = 0`,
`c = vol B(0, 1)`, `r = 1/2`, `R = 3/4`) gives a subsequence, a limit manifold `Q`, a set `V ⊆ Q`
with compact closure and maps `Q → ℝ/ℤ` (the charts followed by the inclusion of the connected
component) whose images of `V` contain the closed `1/2`-ball about `0` of the time-`0` metric. -/
theorem staticCircle_exists_baseTime_capture :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∃ Q : Type, ∃ top : TopologicalSpace Q, letI := top
      ∃ V : Set Q, IsCompact (closure V) ∧ ∃ Φ : ℕ → Q → AddCircle (1 : ℝ),
        ∀ k, riemannianClosedBallOf (staticCircle 0) 0 (1 / 2) ⊆ Φ k '' V := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  obtain ⟨hpos, hfin⟩ := staticCircle_volume_ball_one
  obtain ⟨phi, hphi, Q, top, charts, hman, hT2, hsc, gQ, V, q, Φ, G, hV, -, -, -, hcapture, -,
      -, -⟩ :=
    exists_baseTime_stage (M := fun _ : ℕ => AddCircle (1 : ℝ)) (fun _ => staticCircle)
      (fun _ => 0) (τ := 1) (D := 1) (C := 0)
      (c := (riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) (staticCircle 0)
        (riemannianBallOf (staticCircle 0) 0 1)).toReal) (r := 1 / 2) (R := 3 / 4) one_pos
      (fun _ => isRicciFlowOn_staticCircle.mono (subset_univ _))
      (fun _ _ _ => isClosed_closure.isCompact)
      (fun _ σ _ z _ => (curvDerivNorm_staticCircle σ z).le)
      (ENNReal.toReal_pos hpos.ne' hfin) (fun _ => (ENNReal.ofReal_toReal hfin).le)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨phi, hphi, Q, top, V, hV, fun k x => (Φ k x : AddCircle (1 : ℝ)), fun k => by
    simpa only [image_image] using hcapture k⟩

end RicciFlow.Geometry.LocalFlowLimitAdapter.TwoSidedStaticExamples

end

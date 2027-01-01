/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitTwoSidedStaticUniform
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitTwoSidedStaticExamples

/-!
# Non-vacuity of the strong base-time stage of `P′`

The strong static base-time stage `exists_baseTime_stage_uniform` (the first part of the pointed
limit `P′` in the proof of Bamler's Theorem 9.24, in the one-stage form of scout S-PP, with the
uniform two-sided bound `(S)` of review R-B1A1 F1) applied, with every hypothesis discharged, to
the constant sequence of the static flat circle `(ℝ/ℤ, dθ²)`
(`Bamler.StdParabolic.StaticCircle.staticCircle`), with the data of the example
`TwoSidedStaticExamples.staticCircle_exists_baseTime_capture`: backward room `[-1, 0]`, `D = 1`,
`C = 0`, `c = vol B(0, 1) > 0`, capture radius `1/2` and image radius `3/4`.

- `staticCircle_exists_baseTime_uniform`: the capture of the closed `1/2`-ball, the pull-back
  identity tying `G k` to the circle metric, and `(S)` for the pulled-back metrics.
-/

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open Bamler.StdParabolic.StaticCircle
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter.TwoSidedStaticUniformExamples

/-- **The strong base-time stage applies to the static flat circle.** For the constant sequence
of the static flat circle, `exists_baseTime_stage_uniform` (backward room `[-1, 0]`, `D = 1`,
`C = 0`, `c = vol B(0, 1)`, `r = 1/2`, `R = 3/4`) gives a subsequence, a limit manifold `Q` with
metric `gQ`, an open `V ⊆ Q` with compact closure, partial diffeomorphisms `Φ k` into the
connected component of `0` whose images of `V` contain the closed `1/2`-ball about `0` of the
time-`0` metric, and the pulled-back metrics `G k` on `V`, which satisfy the uniform two-sided
bound `(S)` against `gQ` on all of `V`. -/
theorem staticCircle_exists_baseTime_uniform :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∃ Q : Type, ∃ top : TopologicalSpace Q, letI := top
      ∃ charts : ChartedSpace ℝ Q, letI := charts
      ∃ hman : IsManifold 𝓘(ℝ, ℝ) ∞ Q, letI := hman
      ∃ hT2 : T2Space Q, letI := hT2
      ∃ (gQ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) Q) (V : Opens Q)
        (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Q
          (connectedComponentOpen (I := 𝓘(ℝ, ℝ)) (0 : AddCircle (1 : ℝ))) ∞)
        (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, ℝ) V),
        IsCompact (closure (V : Set Q)) ∧
        (∀ k, riemannianClosedBallOf (staticCircle 0) 0 (1 / 2) ⊆
          Subtype.val '' (Φ k '' (V : Set Q))) ∧
        (∀ k (x : V) (v w : TangentSpace 𝓘(ℝ, ℝ) x), (G k).inner x v w =
          ((staticCircle 0).restrictOpen
            (connectedComponentOpen (I := 𝓘(ℝ, ℝ)) (0 : AddCircle (1 : ℝ)))).inner
            (Φ k x) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Φ k) (x : Q) v)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Φ k) (x : Q) w)) ∧
        ∀ ε > 0, ∀ᶠ k in atTop, ∀ (x : V) (v : TangentSpace 𝓘(ℝ, ℝ) x),
          (1 - ε) * (gQ.restrictOpen V).inner x v v ≤ (G k).inner x v v ∧
          (G k).inner x v v ≤ (1 + ε) * (gQ.restrictOpen V).inner x v v := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  obtain ⟨hpos, hfin⟩ := TwoSidedStaticExamples.staticCircle_volume_ball_one
  obtain ⟨phi, hphi, Q, top, charts, hman, hT2, hsc, gQ, V, q, Φ, G, hV, -, -, -, hcapture, -,
      hmetric, -, hS⟩ :=
    exists_baseTime_stage_uniform (M := fun _ : ℕ => AddCircle (1 : ℝ)) (fun _ => staticCircle)
      (fun _ => 0) (τ := 1) (D := 1) (C := 0)
      (c := (riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) (staticCircle 0)
        (riemannianBallOf (staticCircle 0) 0 1)).toReal) (r := 1 / 2) (R := 3 / 4) one_pos
      (fun _ => isRicciFlowOn_staticCircle.mono (subset_univ _))
      (fun _ _ _ => isClosed_closure.isCompact)
      (fun _ σ _ z _ => (curvDerivNorm_staticCircle σ z).le)
      (ENNReal.toReal_pos hpos.ne' hfin) (fun _ => (ENNReal.ofReal_toReal hfin).le)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨phi, hphi, Q, top, charts, hman, hT2, gQ, V, Φ, G, hV, hcapture, hmetric, hS⟩

end RicciFlow.Geometry.LocalFlowLimitAdapter.TwoSidedStaticUniformExamples

end

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicK
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicExamples

/-!
# Proposition 9.17(b) without K: non-vacuity on the shrinking sphere

Consumers of `RegularPartIntrinsicK` (Bamler, *Compactness theory of the space of super Ricci
flows*, Inventiones 2023, Proposition 9.17(b), TeX l.5164, proof l.5338–5355) on IC-16's
shrinking round 2-sphere `sphereFlow` with its identity chart `sphereChart`
(module `RegularPartIntrinsicExamples`). Every slice is compact and regular, so the ball form
holds with `K = X_t`, and along the worldlines `s ↦ (s, a)` the distance `√(-s) d_{g₀}(a₁, a₂)`
decreases as `s ↗ t`. On a smooth flow `d_{g_t} = d_t` holds anyway: these instances show that the
hypotheses are jointly satisfiable with the standing ones, not that the conclusion is new there.
-/

open Set Filter Topology
open DifferentialGeometry RicciFlow.Geometry Bamler.MetricFlow
open scoped Manifold ENNReal NNReal

namespace Bamler.SmoothFlow.ShrinkingRoundSphere

/-- **The ball form of Proposition 9.17(b) on the shrinking sphere** (TeX l.5164, in the reading
of R-917), with `K = X_t`: every slice is compact and regular. -/
theorem ballForm_sphereFlow (t : Iio (0 : ℝ)) (x : sphereFlow.Slice t) (R : ℝ≥0∞) :
    ∃ K : Set (sphereFlow.Slice t), IsCompact K ∧
      (∀ z ∈ K, (⟨t, z⟩ : sphereFlow.SpaceTime) ∈ sphereFlow.regularPart) ∧
      ∀ z, sphereFlow.regularSliceEDist t x z < R → z ∈ K :=
  have : CompactSpace (sphereFlow.Slice t) := RiemannianSlice.instCompactSpace (flow t)
  ⟨univ, isCompact_univ, fun _ _ => regularPart_sphereFlow ▸ mem_univ _, fun _ _ => mem_univ _⟩

/-- **The printed limit hypothesis of Proposition 9.17(b) (TeX l.5164) along the worldlines of
the identity chart** (its `liminf` half): `d_{g_s}(a₁, a₂) = √(-s) d_{g₀}(a₁, a₂)` is at least
`d_{g_t}(a₁, a₂)` for `s < t`. -/
theorem worldline_liminf_sphereFlow (t : Iio (0 : ℝ)) (a₁ a₂ : S2) :
    ∀ δ : ℝ≥0∞, 0 < δ → ∃ τ < (t : ℝ), ∀ s : Iio (0 : ℝ), τ < s → s < t →
      ∀ (hs₁ : (s : ℝ) ∈ sphereChart.times) (hs₂ : (s : ℝ) ∈ sphereChart.times),
        sphereFlow.regularSliceEDist t
            (sphereChart.slice ⟨t, (mem_openTimes_sphereChart t).1⟩ a₁)
            (sphereChart.slice ⟨t, (mem_openTimes_sphereChart t).1⟩ a₂) ≤
          sphereFlow.regularSliceEDist s (sphereChart.slice ⟨s, hs₁⟩ a₁)
            (sphereChart.slice ⟨s, hs₂⟩ a₂) + δ := by
  refine fun δ _ => ⟨(t : ℝ) - 1, by linarith, fun s _ hst _ _ => le_trans ?_ le_self_add⟩
  calc sphereFlow.regularSliceEDist t a₁ a₂
      = ENNReal.ofReal (Real.sqrt (-(t : ℝ)) * dist (RiemannianSlice.ofManifold metric a₁)
          (RiemannianSlice.ofManifold metric a₂)) :=
        (regularSliceEDist_sphereFlow t a₁ a₂).1.trans (edist_sphereFlow t a₁ a₂)
    _ ≤ ENNReal.ofReal (Real.sqrt (-(s : ℝ)) * dist (RiemannianSlice.ofManifold metric a₁)
          (RiemannianSlice.ofManifold metric a₂)) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
        exact Real.sqrt_le_sqrt (by have : (s : ℝ) < t := hst; linarith)
    _ = sphereFlow.regularSliceEDist s a₁ a₂ :=
        ((regularSliceEDist_sphereFlow s a₁ a₂).1.trans (edist_sphereFlow s a₁ a₂)).symm

/-- **Non-vacuity of the openness argument of Proposition 9.17(b)** (TeX l.5351),
`exists_mem_nhds_regularBall_subset`, on the shrinking sphere: its hypotheses (time-independent
slice transitions, the left-open interval `(-∞, 0)`, the ball form) hold at every time, point
and radius `R < ∞`. -/
theorem compactBalls_sphereFlow_of_ballForm (t : Iio (0 : ℝ)) (x : sphereFlow.Slice t)
    {R : ℝ≥0∞} (hR : R ≠ ⊤) :
    ∃ U ∈ 𝓝 (⟨t, x⟩ : sphereFlow.SpaceTime), ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ s : Iio (0 : ℝ), s < t →
      sphereFlow.IsIntrinsicAt s → ∀ y : sphereFlow.Slice s,
        (⟨s, y⟩ : sphereFlow.SpaceTime) ∈ U →
        ∃ K : Set (sphereFlow.Slice s), IsCompact K ∧
          (∀ z ∈ K, (⟨s, z⟩ : sphereFlow.SpaceTime) ∈ sphereFlow.regularPart) ∧
          ∀ z, sphereFlow.regularSliceEDist s y z < R + ε → z ∈ K := by
  obtain ⟨K, hKc, hKR, hball⟩ := ballForm_sphereFlow t x R
  exact exists_mem_nhds_regularBall_subset isHConcentrated_sphereFlow.transitionsTimeIndependent
    ordConnected_Iio forall_exists_lt_Iio (regularPart_sphereFlow ▸ mem_univ _) hR hKc hKR hball

/-- **Non-vacuity of Proposition 9.17(b) without K** (TeX l.5164): on the shrinking sphere every
hypothesis of `IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist_of_worldlines` holds, for every
time and every pair of points of the identity chart (`H₂`-concentration, intrinsic at every
time, the left-open interval `(-∞, 0)`, the ball form with `K = X_t`, the worldline `liminf`),
and the theorem applies. -/
theorem regularSliceEDist_eq_edist_sphereFlow_of_worldlines (t : Iio (0 : ℝ)) (a₁ a₂ : S2) :
    sphereFlow.regularSliceEDist t (sphereChart.slice ⟨t, (mem_openTimes_sphereChart t).1⟩ a₁)
        (sphereChart.slice ⟨t, (mem_openTimes_sphereChart t).1⟩ a₂) =
      edist (sphereChart.slice ⟨t, (mem_openTimes_sphereChart t).1⟩ a₁)
        (sphereChart.slice ⟨t, (mem_openTimes_sphereChart t).1⟩ a₂) :=
  isAlmostAlwaysIntrinsic_sphereFlow.regularSliceEDist_eq_edist_of_worldlines
    isHConcentrated_sphereFlow ordConnected_Iio forall_exists_lt_Iio sphereChart sphereChart
    (mem_openTimes_sphereChart t) (mem_openTimes_sphereChart t) a₁ a₂
    (ballForm_sphereFlow t _ _) (worldline_liminf_sphereFlow t a₁ a₂)

/-- **Non-vacuity of `IsAlmostAlwaysIntrinsic.regularSliceEDist_eq_edist_of_regularBall`** (the
ball form of Proposition 9.17(b), TeX l.5164, without the limit hypothesis) on the shrinking
sphere, at every time and pair of points. -/
theorem regularSliceEDist_eq_edist_sphereFlow_of_regularBall (t : Iio (0 : ℝ))
    (x₁ x₂ : sphereFlow.Slice t) : sphereFlow.regularSliceEDist t x₁ x₂ = edist x₁ x₂ := by
  obtain ⟨K, hKc, hKR, hball⟩ := ballForm_sphereFlow t x₁ (edist x₁ x₂)
  exact isAlmostAlwaysIntrinsic_sphereFlow.regularSliceEDist_eq_edist_of_regularBall
    isHConcentrated_sphereFlow ordConnected_Iio forall_exists_lt_Iio
    (regularPart_sphereFlow ▸ mem_univ _) hKc hKR hball

end Bamler.SmoothFlow.ShrinkingRoundSphere

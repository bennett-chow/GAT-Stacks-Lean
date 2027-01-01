/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineBallCapture
import RicciFlow.VolumeDichotomy.WorldlineFlowBoxNeighborhood

/-! # Actual bounded-distance first exit implies forward endpoint continuation -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I)
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- The geometric endpoint step on the actual regular spacetime. Genuine
partial slice maps, their actual quadratic comparison and bounded distance
produce compact lifts; the worldline therefore continues past the endpoint.
The later points are explicitly the original worldline, not arbitrary points. -/
theorem worldline_continues_of_bounded_distance_and_slice_capture
    (x : F.regularPart) (u : ℕ → ℝ)
    (hu : ∀ j, u j ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes x)
    {b : ℝ} (ht : Tendsto u atTop (𝓝 b)) (hb : b ∈ interior I)
    (n : ℕ) (p : SliceManifold F b n) {D R C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hcompact : IsCompact (riemannianClosedBallOf (SliceManifold.metric F b n) p R))
    (Φ : ∀ j, PartialDiffeomorph (𝓡 n) (𝓡 n)
      (SliceManifold F b n) (SliceManifold F (u j) n) ∞)
    (q : ∀ j, SliceManifold F (u j) n)
    (hq : ∀ j, (q j : F.regularPart) =
      (F.regularPartSpacetime hI hIn hcompat).survivalPoint x (u j))
    (hsource : ∀ j, riemannianClosedBallOf (SliceManifold.metric F b n) p R ⊆ (Φ j).source)
    (hlower : ∀ j z, z ∈ riemannianClosedBallOf (SliceManifold.metric F b n) p R →
      ∀ v : TangentSpace (𝓡 n) z,
      (SliceManifold.metric F b n).inner z v v ≤ C ^ 2 *
        (SliceManifold.metric F (u j) n).inner (Φ j z)
          (mfderiv (𝓡 n) (𝓡 n) (Φ j : _ → _) z v)
          (mfderiv (𝓡 n) (𝓡 n) (Φ j : _ → _) z v))
    (hvalues : ∀ j z, z ∈ riemannianClosedBallOf (SliceManifold.metric F b n) p R →
      (Φ j z : F.regularPart) =
        (F.regularPartSpacetime hI hIn hcompat).survivalPoint (z : F.regularPart) (u j))
    (hmargin : C * (D + 1) + 1 < R)
    (hbound : ∀ᶠ j in atTop, riemannianEDistOf (SliceManifold.metric F (u j) n)
      (Φ j p) (q j) ≤ ENNReal.ofReal D)
    {J : Set ℝ} (hJ : IsCompact J)
    (hsurv : ∀ z ∈ riemannianClosedBallOf (SliceManifold.metric F b n) p R,
      J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (z : F.regularPart))
    (hwindow : ∀ᶠ j in atTop, u j ∈ J) :
    ∃ ε > 0, Ioo (b - ε) (b + ε) ⊆
      (F.regularPartSpacetime hI hIn hcompat).survivalTimes x := by
  let S := F.regularPartSpacetime hI hIn hcompat
  let K := riemannianClosedBallOf (SliceManifold.metric F b n) p R
  let lift := SliceManifold.toSpacetimeSlice (F := F) (t := b) (n := n) hI hIn hcompat
  have hKlift : IsCompact (lift '' K) := hcompact.image
    (SliceManifold.continuous_toSpacetimeSlice hI hIn hcompat)
  apply worldline_continues_of_compact_lifts S x u hu ht hb hKlift hJ
  · rintro _ ⟨z, hz, rfl⟩ s hs
    exact hsurv z hz hs
  · exact hwindow
  · filter_upwards [hbound] with j hj
    obtain ⟨z, hz, heq⟩ := worldline_ball_capture (SliceManifold.metric F b n)
      (SliceManifold.metric F (u j) n) (Φ j) p hD hC hcompact
      (hsource j) (hlower j) hmargin (q j) hj
    refine ⟨lift z, mem_image_of_mem lift hz, ?_⟩
    change S.survivalPoint (z : F.regularPart) (u j) = S.survivalPoint x (u j)
    rw [← hvalues j z hz, heq, hq]

end RicciFlow.VolumeDichotomy

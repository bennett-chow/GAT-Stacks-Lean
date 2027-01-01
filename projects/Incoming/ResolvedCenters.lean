/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted assembly of the cover on the resolution.
-/
import VolumeCenters

/-! # Use the Sobolev inequality where it was proved

On an open part of a resolution the intrinsic distance may a priori be
larger than the distance in the entire regular locus. The ball comparison
only uses this direction of the inequality. The centers are transported
back to the original labels without changing the completion or marking.
-/

noncomputable section

open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck
open Projective

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℝ, F) ∞ U]
    [T2Space U] [SigmaCompactSpace U] [PreconnectedSpace U]
    {G P Q : Type*} [TopologicalSpace G] [MetricSpace P] [CompactSpace P] [MetricSpace Q]

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, F)
local notation "vol" => riemannianVolumeMeasure II U

/-- Apply the uniform Sobolev estimate and the volume bound directly on
the resolution open. The labels need only cover the common open. -/
theorem resolved_centers (c : U → G) (hc : Continuous c) (hs : Function.Surjective c)
    (g : ℝ → SmoothRiemannianMetric II U)
    (ν : Measure U) [IsFiniteMeasure ν] (dom : ∀ᶠ t in 𝓝[>] (0 : ℝ), vol (g t) ≤ ν)
    (sob : ∃ S q : ℝ, 0 < S ∧ 1 < q ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), OutgoingSobolev (g t) S q)
    (B : ℝ → Slice P) (a : ∀ t, G → (B t).space) (b : G → P)
    (d : ℝ → G → G → ℝ) (D : G → G → ℝ) (hD : ∀ x y, dist (b x) (b y) = D x y)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), Continuous (a t) ∧ DenseRange (a t) ∧
      (∀ x, (B t).map (a t x) = b x) ∧ (∀ x y, dist (a t x) (a t y) = d t x y))
    (short : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x y,
      d t (c x) (c y) ≤ (riemannianEDistOf (g t) x y).toReal)
    (j : P → Q) (hj : Continuous j) (ij : Function.Injective j) (C : ℝ) (hC : 0 < C)
    (hor : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x y, dist (j (b x)) (j (b y)) ≤ C * d t x y)
    (up : PairUpper d D) : RegularCenters d D := by
  obtain ⟨S, q, hS, hq, hsob⟩ := sob
  have cov := outgoing_centers_of_sobolev (l := 𝓝[>] (0 : ℝ))
    (fun t => (B t).map) (fun t => a t ∘ c) (b ∘ c) j hj ij
    (h.mono fun _ ht =>
      ⟨ht.1.comp hc, by rw [DenseRange, Set.range_comp, hs.range_eq, Set.image_univ]; exact ht.2.1⟩)
    (h.mono fun t ht => ⟨(B t).continuous, fun x => ht.2.2.1 (c x)⟩) C hC
    (by
      filter_upwards [h, hor] with t ht hh
      intro x y
      simpa only [Function.comp_apply, ht.2.2.2] using hh (c x) (c y))
    g id (fun t => vol (g t)) ν dom
    (Eventually.of_forall fun _ => MeasurePreserving.id _)
    (by
      filter_upwards [h, short] with t ht hle
      intro x y
      rw [edist_dist, Function.comp_apply, Function.comp_apply, ht.2.2.2]
      exact (ENNReal.ofReal_le_ofReal (hle x y)).trans ENNReal.ofReal_toReal_le)
    hS hq hsob (by
      intro x y r hr
      filter_upwards [h, up (c x) (c y) r hr] with t ht hu
      simpa only [Function.comp_apply, hD, ht.2.2.2] using hu)
  intro r hr
  obtain ⟨n, u, he⟩ := cov r hr
  refine ⟨n, c ∘ u, ?_⟩
  filter_upwards [h, he] with t ht hh
  intro x
  simpa only [ht.2.2.1, ht.2.2.2, Function.comp_apply, hD] using hh (a t x)

end MMPCheck
end

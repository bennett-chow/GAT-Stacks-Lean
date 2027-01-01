/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import OutgoingMarking
import OutgoingBalls
import RicciFlow.Geometry.Manifold.IntrinsicCompletionMarking

/-! # From the horizontal tensor bound to marked graph centers

The smooth ambient manifold has its own Riemannian metric. The limiting
metric on the possibly singular image is fixed separately. No differential
structure on that image is used.
-/

open Filter Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {B : Type*} [TopologicalSpace B] [ChartedSpace K B] [IsManifold J ∞ B]
    [T2Space B] [CompactSpace B] [PreconnectedSpace B]

private local instance : MeasurableSpace M := borel M

/-- The two markings agree on every incoming slice. The very same outgoing
marking is onto, extends the prescribed regular labels, and has a graph
covered uniformly by finitely many fixed regular labels. -/
theorem outgoing_marking_and_centers {G Y : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MetricSpace Y] [CompactSpace Y]
    {Z : ℝ → Type*} [∀ t, MetricSpace (Z t)] [∀ t, CompactSpace (Z t)]
    (π₀ : ∀ t, Z t → Y) (a : ∀ t, G → Z t) (b : G → Y)
    (onto : ∀ᶠ t in 𝓝[<] (0 : ℝ), Function.Surjective (π₀ t))
    (incoming : markedAt π₀ (𝓝[<] 0))
    (ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), Continuous (a t) ∧ DenseRange (a t)) (hb : DenseRange b)
    (ι : Y → B) (hi : Continuous ι) (hj : Function.Injective ι)
    (g : ℝ → SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J B)
    (j : G → M) (f : M → B) (hf : ContMDiff I J 1 f) (hfj : ∀ x, f (j x) = ι (b x))
    (C : ℝ≥0) (hC : 0 < C)
    (quad : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x (v : TangentSpace I x),
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤
        (C : ℝ) ^ 2 * (g t).inner x v v)
    (iso : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x y,
      edist (a t x) (a t y) = riemannianEDistOf (g t) (j x) (j y))
    (μ : ℝ → Measure G) (ν : Measure G) [IsFiniteMeasure ν]
    (dom : ∀ᶠ t in 𝓝[>] (0 : ℝ), μ t ≤ ν)
    (hpush : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      MeasurePreserving j (μ t) (riemannianVolumeMeasure I M (g t)))
    {S q : ℝ} (hS : 0 < S) (hq : 1 < q)
    (sob : ∀ᶠ t in 𝓝[>] (0 : ℝ), OutgoingSobolev (g t) S q)
    (upper : ∀ x y, ∀ r : ℝ, 0 < r →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (a t x) (a t y) ≤ dist (b x) (b y) + r) :
    ∃ π : ∀ t, Z t → Y, (∀ t, t ≤ 0 → π t = π₀ t) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℝ), Function.Surjective (π t)) ∧ markedAt π (𝓝[<] 0) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Continuous (π t) ∧ ∀ x, π t (a t x) = b x) ∧
      ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (u : Fin n → G),
        ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z, ∃ i,
          dist z (a t (u i)) ≤ r ∧ dist (π t z) (b (u i)) ≤ r := by
  let : PseudoMetricSpace B := h.toPseudoMetricSpace
  let : MetricSpace B := MetricSpace.ofT0PseudoMetricSpace B
  have horiz : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x y,
      edist (ι (b x)) (ι (b y)) ≤ (C : ℝ≥0∞) * edist (a t x) (a t y) := by
    filter_upwards [quad, iso] with t ht he
    intro x y
    rw [← hfj x, ← hfj y, he x y]
    exact riemannianEDistOf_map_le_of_quad_bound (g t) h f C hC hf ht (j x) (j y)
  obtain ⟨π, hfix, hs, hinc, hp, hreg⟩ :=
    outgoing_marking_family π₀ a b ι onto incoming (ha.mono fun _ h' => h'.2) hb hi hj C horiz
  refine ⟨π, hfix, hs, hinc, hp, ?_⟩
  exact outgoing_centers_of_sobolev π a b ι hi hj ha hp C (NNReal.coe_pos.mpr hC) hreg
    g j μ ν dom hpush (iso.mono fun _ ht x y => (ht x y).le) hS hq sob upper

end MMPCheck.Projective

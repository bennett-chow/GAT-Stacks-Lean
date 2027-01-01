/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing horizontal estimate.
-/
import HorizontalInputs
import OutgoingHorizontal

/-! # Geometric interface for the outgoing marking

The mesh and the trace are fixed before testing directions. For each line
we need compact convergence of potentials and the actual Levi identities.
No differential bound on the limiting map is included.
-/

noncomputable section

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

/-- On each holomorphic test line the potentials represent the difference
of the current form and the scaled pullback. A smooth cutoff outside the
closed test disk is allowed. Only values converge. -/
def HorizontalTests {G : Type*} [TopologicalSpace G] (n : ℕ) (α K : ℝ)
    (g : ℝ → SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J B)
    (j : G → M) (f : M → B) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ S D : ℕ → ℕ → G → ℝ,
    (∀ᶠ N in atTop, HorizontalNodes n N α K (t / N) (S N) (D N)) ∧
    ∀ y : G, ∀ v : TangentSpace I (j y),
    ∃ (r : ℝ) (x : ℂ → G) (σ : ℂ → ℝ) (u : ℕ → ℂ → ℝ) (p : ℂ → ℝ), 0 < r ∧
      x 0 = y ∧ σ 0 = h.inner (f (j y)) (mfderiv I J f (j y) v) (mfderiv I J f (j y) v) ∧
      ContDiff ℝ ∞ p ∧
      Complex.diskLevi p 0 = (g t).inner (j y) v v - (α / n - K * t) * σ 0 ∧
      TendstoUniformlyOn u p atTop (Metric.closedBall 0 r) ∧
      ∀ᶠ N in atTop, ContDiff ℝ ∞ (u N) ∧ ∃ A : ℂ → ℝ,
        ∀ z : ℂ, ‖z‖ < r → 0 ≤ A z ∧ σ z ≤ S N N (x z) * A z ∧
          Complex.diskLevi (u N) z = A z - (α / n - K * t) * σ z

/-- From the mesh and compact test data to the common finite centers. -/
def HorizontalToCenters : Prop :=
  ∀ {G Y : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MetricSpace Y] [CompactSpace Y]
    {Z : ℝ → Type*} [∀ t, MetricSpace (Z t)] [∀ t, CompactSpace (Z t)]
    (π₀ : ∀ t, Z t → Y) (a : ∀ t, G → Z t) (b : G → Y)
    (_ : ∀ᶠ t in 𝓝[<] (0 : ℝ), Function.Surjective (π₀ t))
    (_ : markedAt π₀ (𝓝[<] 0))
    (_ : ∀ᶠ t in 𝓝[>] (0 : ℝ), Continuous (a t) ∧ DenseRange (a t)) (_ : DenseRange b)
    (ι : Y → B) (_ : Continuous ι) (_ : Function.Injective ι)
    (g : ℝ → SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J B)
    (j : G → M) (f : M → B) (_ : ContMDiff I J 1 f) (_ : ∀ x, f (j x) = ι (b x))
    (n : ℕ) (α K : ℝ) (_ : 0 < n) (_ : 0 < α) (_ : 0 ≤ K)
    (_ : HorizontalTests n α K g h j f)
    (_ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x y,
      edist (a t x) (a t y) = riemannianEDistOf (g t) (j x) (j y))
    (μ : ℝ → Measure G) (ν : Measure G) [IsFiniteMeasure ν]
    (_ : ∀ᶠ t in 𝓝[>] (0 : ℝ), μ t ≤ ν)
    (_ : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      MeasurePreserving j (μ t) (riemannianVolumeMeasure I M (g t)))
    {S q : ℝ} (_ : 0 < S) (_ : 1 < q)
    (_ : ∀ᶠ t in 𝓝[>] (0 : ℝ), OutgoingSobolev (g t) S q)
    (_ : ∀ x y, ∀ r : ℝ, 0 < r →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (a t x) (a t y) ≤ dist (b x) (b y) + r),
    ∃ π : ∀ t, Z t → Y, (∀ t, t ≤ 0 → π t = π₀ t) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℝ), Function.Surjective (π t)) ∧ markedAt π (𝓝[<] 0) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Continuous (π t) ∧ ∀ x, π t (a t x) = b x) ∧
      ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (u : Fin n → G),
        ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z, ∃ i,
          dist z (a t (u i)) ≤ r ∧ dist (π t z) (b (u i)) ≤ r

end MMPCheck.Projective

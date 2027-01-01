/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.ReferenceNormalization
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-!
# Propagation of splitting on a fixed ball through changing triangular corrections

Every compact observation ball inherits arbitrarily accurate splitting in the
same reference coordinates. Bishop–Gromov supplies the relative mass bound.
-/

noncomputable section

open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- A tolerance chosen before the complete manifold restricts concentric
splitting maps from a fixed outer ball to a fixed inner ball. -/
theorem exists_pos_fixed_ball_splitting_restriction {r R ε : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hε : 0 < ε) : ∃ θ > 0,
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
      {g : SmoothRiemannianMetric I M}, RiemannianMetricComplete g →
      ∀ {o : M} {k : ℕ} {v : Fin k → M → ℝ},
      ricciBoundedBelowOn g (riemannianBallOf g o R)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-1)) →
      IsComponentSplittingOnBall g v o R θ → IsComponentSplittingOnBall g v o r ε := by
  let V := hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1)
  let D := V R / V r
  have hD : 0 < D := div_pos (hyperbolicRadialVolume_pos zero_le_one (hr.trans_le hrR))
    (hyperbolicRadialVolume_pos zero_le_one hr)
  let θ := ε / (D + 2)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθeq : θ * (D + 2) = ε := div_mul_cancel₀ _ (by positivity)
  have hθε : θ ≤ ε := by rw [← hθeq]; exact le_mul_of_one_le_right hθ.le (by linarith)
  have hDθ : D * θ ^ 2 < ε ^ 2 := by
    rw [← hθeq, mul_pow, mul_comm (θ ^ 2)]
    exact mul_lt_mul_of_pos_right (by nlinarith [sq_nonneg D]) (sq_pos_of_pos hθ)
  refine ⟨θ, hθ, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o k v hRic h
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨h0, hfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg o hr
  apply h.of_subset_of_mass_le hr hrR hε hθε hD.le hDθ (riemannianBallOf_mono g o hrR) h0 hfin
  exact riemannianBallOf_volume_le_hyperbolic_ratio g hg o zero_le_one hr hrR (by simpa using hRic)

/-- In an almost nonnegative Ricci sequence, increasingly accurate positive
triangular corrections on each larger ball and splitting of the original
coordinates on a single fixed ball suffice for those same coordinates to
split every fixed ball. -/
theorem eventually_splitting_on_fixed_balls_of_reference_normalization
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {k : ℕ} (u : ∀ i, Fin k → M i → ℝ) {s : ℝ} (hs : 0 < s)
    (hRic : ∀ R : ℝ, s ≤ R → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-1)))
    (href : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, IsComponentSplittingOnBall (g i) (u i) (o i) s ε)
    (hlarge : ∀ R : ℝ, s ≤ R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∃ A : Matrix (Fin k) (Fin k) ℝ, A.IsLowerTriangular ∧ (∀ a, 0 < A a a) ∧
        IsComponentSplittingOnBall (g i) (fun a y => ∑ b, A a b * u i b y) (o i) R ε) :
    ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      IsComponentSplittingOnBall (g i) (u i) (o i) r ε := by
  intro r hr ε hε
  let R := max s r
  have hsR : s ≤ R := le_max_left _ _
  have hrR : r ≤ R := le_max_right _ _
  obtain ⟨a, ha, hrestrict⟩ := exists_pos_fixed_ball_splitting_restriction.{u}
    (I := I) hr hrR hε
  let V := hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1)
  let D := V R / V s
  have hD : 0 < D := div_pos (hyperbolicRadialVolume_pos zero_le_one (hs.trans_le hsR))
    (hyperbolicRadialVolume_pos zero_le_one hs)
  obtain ⟨C, hC, η, hη, hEnlarge⟩ := exists_reference_splitting_enlargement_constants.{u}
    (I := I) k hD.le
  let t := min η (a / C)
  have ht : 0 < t := lt_min hη (div_pos ha hC)
  have htη : t ≤ η := min_le_left _ _
  have hCt : C * t ≤ a := by
    rw [mul_comm, ← le_div_iff₀ hC]
    exact min_le_right _ _
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  filter_upwards [hRic R hsR, href t ht, hlarge R hsR t ht] with i hi hsmall hbig
  obtain ⟨A, hAt, hAp, hA⟩ := hbig
  have hm := riemannianBallOf_volume_le_hyperbolic_ratio (g i) (hg i) (o i) zero_le_one hs hsR
    (by simpa using hi)
  exact hrestrict (hg i) hi ((hEnlarge hsR hsmall hm htη hAt hAp hA).mono hCt)

end DifferentialGeometry

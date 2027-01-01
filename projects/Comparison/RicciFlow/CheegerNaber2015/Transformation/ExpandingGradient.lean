/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.ExpandingSplitting
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingPowerTolerance

/-!
# Fixed-ball gradient bounds on an expanding splitting sequence

The positive triangular normalizations give an upper power envelope for the
original scalar gradients, uniformly in the sequence index on each fixed ball.
-/

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory

namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- A splitting tolerance for any prescribed positive growth exponent gives simultaneous
pointwise gradient bounds on each fixed ball of an expanding family. -/
theorem exists_pos_expanding_splitting_gradient_growth
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℕ} (hk : 0 < k) {θ ε : ℝ}
    (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 ∧
    ∀ {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
      [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
      [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
      {g : ∀ i, SmoothRiemannianMetric I (M i)} {o : ∀ i, M i} {scale : ℕ → ℝ}
      {v : ∀ i, Fin k → M i → ℝ} {B : ℕ → ℝ → Matrix (Fin k) (Fin k) ℝ},
      IsExpandingSplittingFamily g o scale v B η →
      ∀ R : ℝ, ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i) (o i) R, ∀ a,
        Real.sqrt (normGradSqFun (g i) (v i a) y) ≤ 2 * (max 2 R) ^ θ := by
  let A : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 4
  obtain ⟨η, hη, hηε, hη1, hpower⟩ := exists_pos_componentSplitting_power_growth_tolerance
    (I := I) hn (a := A) (by dsimp [A]; positivity) hk hθ hε
  refine ⟨η, hη, hηε, hη1, ?_⟩
  intro M _ _ _ _ _ _ _ g o scale v B h R
  let cap (i : ℕ) := 1 / (2 * scale i)
  have hcap (i : ℕ) : cap i = (scale i)⁻¹ / 2 := by dsimp [cap]; field_simp
  let T := max 2 R
  filter_upwards [h.tendsto_harmonicity_radius.eventually (eventually_ge_atTop (2 * T)),
    h.splitting] with i hi hf y hy a
  have hT : T ≤ cap i := by rw [hcap]; linarith
  have hlt : cap i < (scale i)⁻¹ := by
    rw [hcap]
    linarith [inv_pos.mpr (h.scale_pos i)]
  have hRic : ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (cap i))
      (-A / cap i ^ 2) := by
    have he : -A / cap i ^ 2 = -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2 := by
      dsimp only [A, cap]
      field_simp
      ring
    rw [he]
    exact ricciBoundedBelowOn_mono (riemannianBallOf_mono _ _ hlt.le) (h.ricci i)
  obtain ⟨_, _, _, _, _, hgrowth⟩ := hpower (M i) (g i) (h.complete i) (o i)
    ((le_max_left _ _).trans hT) hlt hRic (v i) (h.smooth i) (h.harmonic i)
    (B i) (h.reference i) hf
  exact (hgrowth T ⟨le_max_left _ _, hT⟩).2.2.1 y
    (riemannianBallOf_mono _ _ (le_max_right 2 R) hy) a

end DifferentialGeometry

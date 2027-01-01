/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.OriginalPrefixGram
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Splitting families on expanding original balls

The blowup sequence in Section 3.2 has a harmonicity ball of radius
`1 / scale i` and splitting normalizations up to half that radius. Its
reference normalization is the identity at radius two.
-/

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, SigmaCompactSpace (M i)]

/-- The original geometric data of normalized expanding harmonic splittings.
The positive triangular matrices need only split the radii available at their index. -/
structure IsExpandingSplittingFamily (g : ∀ i, SmoothRiemannianMetric I (M i))
    (o : ∀ i, M i) (scale : ℕ → ℝ) {k : ℕ} (v : ∀ i, Fin k → M i → ℝ)
    (B : ℕ → ℝ → Matrix (Fin k) (Fin k) ℝ) (η : ℝ) : Prop where
  /-- Each metric is complete. -/
  complete : ∀ i, RiemannianMetricComplete (g i)
  /-- The original scales are positive. -/
  scale_pos : ∀ i, 0 < scale i
  /-- The harmonicity radii tend to infinity. -/
  scale_zero : Tendsto scale atTop (𝓝 0)
  /-- The rescaled Ricci lower bound holds on the harmonicity ball. -/
  ricci : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (scale i)⁻¹)
    (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2)
  /-- All components are smooth on that ball. -/
  smooth : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v i j) (riemannianBallOf (g i) (o i) (scale i)⁻¹)
  /-- All components solve the Levi-Civita harmonic equation there. -/
  harmonic : ∀ i j y, y ∈ riemannianBallOf (g i) (o i) (scale i)⁻¹ →
    laplacian (LeviCivita (g i)) (g i) (v i j) y = 0
  /-- The radius-two transformation is the identity. -/
  reference : ∀ i, B i 2 = 1
  /-- The transformed maps split throughout the interval above the reference ball. -/
  splitting : ∀ᶠ i in atTop, ∀ R ∈ Icc (2 : ℝ) (1 / (2 * scale i)),
    (B i R).IsLowerTriangular ∧ (∀ j, 0 < B i R j j) ∧
    IsComponentSplittingOnBall (g i) (fun j y => ∑ b, B i R j b * v i b y) (o i) R η

variable {g : ∀ i, SmoothRiemannianMetric I (M i)} {o : ∀ i, M i} {scale : ℕ → ℝ}
  {k : ℕ} {v : ∀ i, Fin k → M i → ℝ} {B : ℕ → ℝ → Matrix (Fin k) (Fin k) ℝ} {η ε : ℝ}

/-- Increasing the splitting tolerance preserves the geometric family. -/
theorem IsExpandingSplittingFamily.mono (h : IsExpandingSplittingFamily g o scale v B η)
    (hle : η ≤ ε) : IsExpandingSplittingFamily g o scale v B ε where
  complete := h.complete
  scale_pos := h.scale_pos
  scale_zero := h.scale_zero
  ricci := h.ricci
  smooth := h.smooth
  harmonic := h.harmonic
  reference := h.reference
  splitting := by
    filter_upwards [h.splitting] with i hi R hR
    exact ⟨(hi R hR).1, (hi R hR).2.1, (hi R hR).2.2.mono hle⟩

/-- Every fixed ball eventually lies inside the original harmonicity domain. -/
theorem IsExpandingSplittingFamily.tendsto_harmonicity_radius
    (h : IsExpandingSplittingFamily g o scale v B η) :
    Tendsto (fun i => (scale i)⁻¹) atTop atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h.scale_zero, Eventually.of_forall h.scale_pos⟩)

/-- On each fixed ball the rescaled lower bound eventually implies Ricci at least
`-(n-1)`. The same bound is uniform over the index at each chosen radius. -/
theorem IsExpandingSplittingFamily.eventually_ricci_fixed
    (h : IsExpandingSplittingFamily g o scale v B η) (R : ℝ) :
    ∀ᶠ i in atTop, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
  filter_upwards [h.tendsto_harmonicity_radius.eventually (eventually_ge_atTop R),
    h.scale_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with i hr hs
  intro y hy z
  have hsq : scale i ^ 2 ≤ 1 := by nlinarith [h.scale_pos i]
  have hcoeff : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2)) ≤
      -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * scale i ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E - 1)]
  exact (mul_le_mul_of_nonneg_right hcoeff (metric_inner_self_nonneg (g i) y z)).trans
    (h.ricci i y (riemannianBallOf_mono _ _ hr hy) z)

end DifferentialGeometry

/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalRadiusGradientTolerance

/-! Vanishing original scalar errors give sharp gradients at varying radii. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original normalized scalar errors tending to zero give sharp gradients on
balls of any varying positive radii, with the actual inverse-square Ricci scaling.
No a priori pointwise gradient bound is assumed. -/
theorem eventually_original_radius_gradient_le_one_add
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) (R : ℕ → ℝ) (hR : ∀ i, 0 < R i)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hδzero : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (2 * R i))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ i) / R i ^ 2))
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i)
      (riemannianBallOf (g i) (o i) (2 * R i)))
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) (2 * R i) →
      laplacian (LeviCivita (g i)) (g i) (u i) x = 0) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ i, IntegrableOn (fun x => (normGradSqFun (g i) (u i) x - 1) ^ 2)
      (riemannianBallOf (g i) (o i) (2 * R i)) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i, (∫ x in riemannianBallOf (g i) (o i) (2 * R i),
      (normGradSqFun (g i) (u i) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (δ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) (2 * R i))) →
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ x ∈ riemannianBallOf (g i) (o i) (R i),
      normGradSqFun (g i) (u i) x ≤ 1 + η ∧
        Real.sqrt (normGradSqFun (g i) (u i) x) ≤ 1 + η := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hGi hG η hη
  obtain ⟨ε, hε, _, hgood⟩ :=
    exists_pos_original_radius_gradient_tolerance (I := I) hn hη
  filter_upwards [hδzero.eventually (gt_mem_nhds hε)] with i hi
  have hRicε : ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (2 * R i))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-ε) / R i ^ 2) := by
    intro x hx w
    have hcoef := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (neg_le_neg hi.le)
      (Nat.cast_nonneg (Module.finrank ℝ E - 1) : 0 ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
      (sq_nonneg (R i))
    exact (mul_le_mul_of_nonneg_right hcoef (metric_inner_self_nonneg (g i) x w)).trans
      (hRic i x hx w)
  have hGε : (∫ x in riemannianBallOf (g i) (o i) (2 * R i),
      (normGradSqFun (g i) (u i) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      ε ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) (2 * R i)) :=
    (hG i).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hδ i) hi.le 2) measureReal_nonneg)
  exact hgood (M i) (g i) (hg i) (o i) (R i) (hR i) hRicε (u i) (hu i)
    (hharm i) (hGi i) hGε
end DifferentialGeometry

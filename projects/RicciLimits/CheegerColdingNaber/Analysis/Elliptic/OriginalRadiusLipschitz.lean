/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalRadiusGradientExcess
import CheegerColdingNaber.Geometry.Metric.BallGradientLipschitz

/-! Intrinsic Lipschitz constants tending to one from original harmonic errors. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original scaled Ricci and squared-gradient errors construct all-index
intrinsic Lipschitz constants tending to one on the quarter-radius closed
balls. Neither a pointwise gradient bound nor a source Lipschitz bound is
assumed, and the original sequence of manifolds is retained. -/
theorem exists_original_radius_lipschitz_constants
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
    ∃ C : ℕ → ℝ≥0, Tendsto (fun i => (C i : ℝ)) atTop (𝓝 1) ∧
      ∀ i x y, x ∈ riemannianClosedBallOf (g i) (o i) (R i / 4) →
        y ∈ riemannianClosedBallOf (g i) (o i) (R i / 4) →
        edist (u i x) (u i y) ≤ (C i : ℝ≥0∞) * riemannianEDistOf (g i) x y := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hGi hG
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨e, he, hezero, hbound⟩ := exists_nonneg_original_radius_gradient_excess
    M g hg o hn R hR δ hδ hδzero hRic u hu hharm hGi hG
  let C (i : ℕ) : ℝ≥0 := ⟨1 + e i, by linarith [he i]⟩
  refine ⟨C, ?_, ?_⟩
  · change Tendsto (fun i => 1 + e i) atTop (𝓝 1)
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hezero
  · intro i x y hx hy
    have hsub : riemannianBallOf (g i) (o i) (R i) ⊆
        riemannianBallOf (g i) (o i) (2 * R i) := by
      intro z hz
      exact hz.trans_le (ENNReal.ofReal_le_ofReal (by linarith [hR i]))
    have hh := enorm_sub_le_edist_mul_of_ball_gradient_bound (g i) (hg i) (o i)
      (show 0 ≤ R i / 4 from div_nonneg (hR i).le (by norm_num))
      (show 3 * (R i / 4) < R i by linarith [hR i])
      (((hu i).mono hsub).of_le (by simp))
      (K := C i) (fun z hz => (hbound i z hz).2) hx hy
    rw [enorm_sub_rev, ← edist_eq_enorm_sub] at hh
    simpa only [mul_comm] using hh
end DifferentialGeometry

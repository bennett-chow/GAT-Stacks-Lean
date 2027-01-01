/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ByParts.CompleteLaplacianTail

/-! # Uniform absolute Laplacian tails for comparable complete metrics -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.ByParts
variable {E H M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform L1 gradient bounds and tails of lower majorants yield uniform
absolute Laplacian tails, using one fixed reference metric and all larger radii. -/
theorem uniform_absolute_laplacian_tails
    (q : SmoothRiemannianMetric I M) (g : A → SmoothRiemannianMetric I M)
    (hq : RiemannianMetricComplete q) (o : M) (J : Set A) (u v : A → M → ℝ)
    {Λ G : ℝ} (hΛ : 0 < Λ)
    (hg : ∀ t ∈ J, RiemannianMetricComplete (g t))
    (hmetric : ∀ t ∈ J, ∀ x w, q.inner x w w ≤ Λ * (g t).inner x w w)
    (hu : ∀ t ∈ J, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hv : ∀ t ∈ J, Integrable (v t) (riemannianVolumeMeasure I M (g t)))
    (hv0 : ∀ t ∈ J, ∀ x, 0 ≤ v t x)
    (hlower : ∀ t ∈ J, ∀ x, -v t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x)
    (hgi : ∀ t ∈ J, Integrable (fun x =>
      Real.sqrt ((g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)))
      (riemannianVolumeMeasure I M (g t)))
    (hgb : ∀ t ∈ J, (∫ x,
      Real.sqrt ((g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))
      ∂riemannianVolumeMeasure I M (g t)) ≤ G)
    (htail : ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, R₀ ≤ R → ∀ t ∈ J,
      (∫ x in (riemannianClosedBallOf q o R)ᶜ, v t x
        ∂riemannianVolumeMeasure I M (g t)) ≤ ε) :
    ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R, R₀ ≤ R → ∀ t ∈ J,
      (∫ x in (riemannianClosedBallOf q o R)ᶜ,
        |laplacian (LeviCivita (g t)) (g t) (u t) x|
        ∂riemannianVolumeMeasure I M (g t)) ≤ ε := by
  intro ε hε
  obtain ⟨r₀, hr₀, hvTail⟩ := htail (ε / 4) (by positivity)
  refine ⟨max (2 * r₀) (4 * Real.sqrt Λ * G / ε + 1),
    (by positivity), ?_⟩
  intro R hR t ht
  have hRr : 2 * r₀ ≤ R := (le_max_left _ _).trans hR
  have hr : 0 < R / 2 := by linarith only [hRr, hr₀]
  have hRlarge : 4 * Real.sqrt Λ * G / ε ≤ R := by
    have hh := (le_max_right (2 * r₀) _).trans hR
    linarith only [hh]
  have hmul := (div_le_iff₀ hε).mp hRlarge
  have hflux : Real.sqrt Λ * (R / 2)⁻¹ * G ≤ ε / 2 := by
    calc
      _ = (Real.sqrt Λ * G) / (R / 2) := by ring
      _ ≤ ε / 2 := (div_le_iff₀ hr).mpr (by nlinarith only [hmul])
  have hh := integral_abs_laplacian_tail_le q (g t) hq (hg t ht) o hΛ hr
    (hmetric t ht) (hu t ht) (hv t ht) (hv0 t ht) (hlower t ht) (hgi t ht)
  have he : 2 * (R / 2) = R := by ring
  rw [he] at hh
  have hgBound := mul_le_mul_of_nonneg_left (hgb t ht)
    (mul_nonneg (Real.sqrt_nonneg Λ) (inv_pos.mpr hr).le)
  have hvBound := hvTail (R / 2) (by linarith only [hRr]) t ht
  linarith only [hh, hgBound, hflux, hvBound]

end RicciFlow.Analysis.Integration.ByParts

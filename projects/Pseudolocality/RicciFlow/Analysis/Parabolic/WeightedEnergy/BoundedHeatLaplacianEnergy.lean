/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.BoundedBochnerBallEnergy
import RicciFlow.Analysis.Parabolic.WeightedEnergy.HeatLaplacianCylinderEnergy
import RicciFlow.Analysis.Integration.Measure.BoundedMovingCylinder
import RicciFlow.Analysis.Parabolic.WeightedEnergy.SignedBallGradientEnergy

/-! # Volume-normalized actual Laplacian energy -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Flow
open DifferentialGeometry.Analysis.Parabolic.Energy
open DifferentialGeometry.Analysis.Laplacian
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual Hessian trace inequality gives an explicit Laplacian-energy
bound with the retained reference-ball volume. No noncollapse, injectivity or
curvature-derivative bound is assumed. -/
theorem bounded_heat_ball_laplacian_energy_le
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b c d τ C L S G : ℝ} (hflow : IsRicciFlowOn g (Icc a b))
    (hac : a < c) (hcτ : c < τ) (hτd : τ ≤ d) (hdb : d < b)
    (hC : 0 < C) (hL : 0 < L) (hS : 0 ≤ S) (hG : 0 ≤ G)
    (o : M) {r ρ R : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (hρR : ρ < R)
    (hK : IsCompact (riemannianClosedBallOf q o R))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x) t)
    (hbound : ∀ t ∈ Icc c d, ∀ x ∈ riemannianClosedBallOf q o R,
      normGradSqFun (g t) (u t) x ≤ G)
    (hlower : ∀ t ∈ Icc c d, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc c d, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hscalar : ∀ t ∈ Ioo c d, ∀ x ∈ riemannianClosedBallOf q o R,
      -S ≤ DifferentialGeometry.Geometry.Curvature.metricScalarAt (g t) x) :
    (∫ t in τ..d, ∫ x in riemannianClosedBallOf q o r,
      (laplacian (LeviCivita (g t)) (g t) (u t) x) ^ 2
        ∂riemannianVolumeMeasure I M (g t)) ≤
      (Module.finrank ℝ E : ℝ) *
        ((4 * (C * (R - ρ)⁻¹ ^ 2) + S + 2 * (timeCutoffDerivConstant / (τ - c))) *
        ((d - c) * Real.sqrt (L ^ Module.finrank ℝ E) * G *
          (riemannianVolumeMeasure I M q).real (riemannianClosedBallOf q o R))) := by
  have hVK : riemannianClosedBallOf q o r ⊆ riemannianClosedBallOf q o R :=
    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (hrρ.trans hρR).le)
  have hV := hK.of_isClosed_subset
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o r) hVK
  have htrace := heat_laplacian_square_cylinder_le_hessian_energy q g hflow
    (hac.trans hcτ) hτd hdb hV u hu heq
  have henergy := bounded_bochner_ball_hessian_energy_le q g hflow hac hcτ hτd hdb
    hC hL hS hG o hr hrρ hρR hK u hu heq hbound hlower hupper hscalar
  exact htrace.trans (mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg _))

end RicciFlow.Analysis.Parabolic

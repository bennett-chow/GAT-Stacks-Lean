/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalGaussianIntegral

/-!
# Gaussian integration against the actual normal slice volume

The Gaussian gap and the geometric slice time are independent. This form
applies directly to later-volume approximate identities without inserting
an earlier-to-later volume density.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A continuous signed normal amplitude is genuinely integrable against the
actual geometric slice volume and has its exact Gaussian coordinate formula. -/
theorem normalGaussian_slice_integrable_and_representation
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) {h : ℝ} (hh : 0 < h)
    {r R : ℝ} (hR : 0 ≤ R) (hRr : R < r)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Ψ.source = Metric.ball 0 r)
    (htgt : Ψ.target = riemannianBallOf (g p.1) p.2 r)
    (hY : Ψ.toFun = (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)))
    (hd : ∀ v ∈ Metric.ball (0 : E) r, riemannianEDistOf (g p.1) p.2
      (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) = ENNReal.ofReal ‖v‖)
    (a : M → ℝ) (ha : ContinuousOn a (riemannianClosedBallOf (g p.1) p.2 R))
    (hz : ∀ y, y ∉ riemannianClosedBallOf (g p.1) p.2 R → a y = 0) :
    Integrable (fun y => gaussianPhase (Module.finrank ℝ E) h
      ((riemannianEDistOf (g p.1) y p.2).toReal ^ 2) * a y)
      (riemannianVolumeMeasure (I := I) (M := M) (g p.1)) ∧
    (∫ y, gaussianPhase (Module.finrank ℝ E) h
      ((riemannianEDistOf (g p.1) y p.2).toReal ^ 2) * a y
      ∂riemannianVolumeMeasure (I := I) (M := M) (g p.1)) =
      gaussianSpatialAverage h ((Metric.closedBall (0 : E) R).indicator
        (fun v => normalCoordinateDensity b e g p v *
          a (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)))) := by
  let g' : ℝ → SmoothRiemannianMetric I M := fun _ => g p.1
  let e' : Fin (Module.finrank ℝ E) → ∀ q : ℝ × M, TangentSpace I q.2 :=
    fun i q => e i (p.1, q.2)
  have hf (v : E) : orthonormalFrameVector b e' (h, p.2) v =
      orthonormalFrameVector b e p v := rfl
  have hd' (v : E) : normalCoordinateDensity b e' g' (h, p.2) v =
      normalCoordinateDensity b e g p v := rfl
  have hi := normalGaussian_integrable_and_representation b e' g'
    (fun _ q => a q.2.1) 0 (h, p.2) hh hR hRr Ψ hsrc htgt hY hd ha hz
    (fun _ => 1) continuous_const
  have hj := And.intro hi.1 hi.2.2
  simpa only [sub_zero, mul_one, normalCoordinateScalarAmplitude,
    riemannianVolumeDensity_self, hd', hf, g'] using hj

end HeatParametrix

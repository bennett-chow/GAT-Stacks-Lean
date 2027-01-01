/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCoordinateAmplitudes

/-!
# Actual vector support of the complete coordinate parametrix amplitude

The radial distance law is used only inside the genuine normal domain. Nothing
is asserted about the raw totalized exponential composition outside that domain.
This supplies the strict collar needed for the actual zero extension.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Inside an actual normal slice, the complete density-weighted amplitude
vanishes beyond twice the cutoff radius. The earlier time is arbitrary. -/
theorem normalCoordinateParametrixAmplitude_eq_zero_of_two_mul_lt_norm
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (ψ : ℕ → ℝ × (M × M) → ℝ)
    {D : Set (ℝ × (M × M))}
    (hfinite : ∀ q ∈ D, riemannianEDistOf (g q.1) q.2.1 q.2.2 ≠ ⊤)
    {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (s : ℝ) (p : ℝ × M) (v : E)
    (hd : riemannianEDistOf (g p.1) p.2
      (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) = ENNReal.ofReal ‖v‖)
    (hv : 2 * ρ < ‖v‖) : normalCoordinateParametrixAmplitude b e g ψ D ρ N s p v = 0 := by
  have hc : normalCutoff g D ρ
      (p.1, expMap (g p.1) p.2 (orthonormalFrameVector b e p v), p.2) = 0 := by
    apply normalCutoff_eq_zero_of_ofReal_lt g hfinite hρ
    rw [riemannianEDistOf_comm, hd]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hv
  simp only [normalCoordinateParametrixAmplitude, normalParametrixAmplitude, hc, zero_mul, mul_zero]

end HeatParametrix

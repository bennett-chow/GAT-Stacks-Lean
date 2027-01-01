/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.HarmonicApproximation
import RicciFlow.CheegerNaber2015.PoissonHessian.ScaledEnergy

/-! # Uniform quadratic Hessian mean for the error of harmonic replacement -/

noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩

def replacementEnergyFactor (n : ℕ) : ℝ :=
  (1 + 4 * barrierFactor n) ^ 2 * subquadraticFactor n

/-- The bounded-variable-forcing error between a Poisson solution and its harmonic replacement
has uniformly bounded mean squared Hessian on the half ball. -/
theorem mean_hessian_replacement_error_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (x : M) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g x r) (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {u b : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) ∞ u (riemannianBallOf g x r))
    (hb : ContMDiffOn I 𝓘(ℝ) ∞ b (riemannianBallOf g x r))
    (hΔ : ∀ z ∈ riemannianBallOf g x r, |laplacian (LeviCivita g) g u z| ≤ 1)
    (hh : ∀ z ∈ riemannianBallOf g x r, laplacian (LeviCivita g) g b z = 0)
    (he : ∀ z ∈ riemannianBallOf g x r, |b z - u z| ≤ barrierFactor (Module.finrank ℝ E) * r ^ 2) :
    (⨍ z in riemannianBallOf g x (r/2), normSq0S g z 2 (hessTensorAt g (fun w => u w - b w) z)
      ∂riemannianVolumeMeasure I M g) ≤ replacementEnergyFactor (Module.finrank ℝ E) := by
  let A := barrierFactor (Module.finrank ℝ E)
  have hA : 0 < A := barrierFactor_pos _
  have hB : IsOpen (riemannianBallOf g x r) :=
    isOpen_lt (continuous_riemannianEDist g x) continuous_const
  apply mean_hessian_energy_le_of_quadratic_height g hg hn x (by linarith) (by linarith)
    (by positivity : 0 < 1 + 4*A)
  · simpa only [show 2*(r/2) = r by ring] using hRic
  · simpa only [show 2*(r/2) = r by ring] using hu.sub hb
  · rw [show 2*(r/2) = r by ring]
    intro z hz
    rw [abs_sub_comm]
    exact (he z hz).trans (by dsimp only [A]; nlinarith [sq_nonneg r])
  · rw [show 2*(r/2) = r by ring]
    intro z hz
    rw [laplacian_sub_at_of_contMDiffAt (LeviCivita g) g (hu.contMDiffAt (hB.mem_nhds hz))
      (hb.contMDiffAt (hB.mem_nhds hz)),hh z hz,sub_zero]
    exact (hΔ z hz).trans (by linarith)

end DifferentialGeometry.PoissonHessian

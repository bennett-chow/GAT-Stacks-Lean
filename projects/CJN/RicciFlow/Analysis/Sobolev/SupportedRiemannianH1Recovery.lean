/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.CheegerRecoveryEnergy
import RicciFlow.Analysis.Sobolev.RiemannianH1Convergence
import RicciFlow.Analysis.Sobolev.SupportedCheegerRecovery

/-!
# Support-preserving recovery in the actual Riemannian H1 completion

A Riemannian H1 element whose scalar representative vanishes outside one closed
ball admits compact Lipschitz recovery in any strictly larger closed ball.
The actual H1 representatives converge strongly, and their raw metric energies
converge to the exact Cheeger energy. Properness provides compact supports;
finite total volume, curvature bounds and a positive dimension are not required.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction

open Bundle Manifold
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Sobolev
open DifferentialGeometry Geometry.Riemannian Integral.Measure
open Analysis.Parabolic.TensorSpectral Integral.L2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact Lipschitz recovery in one prescribed support buffer converges in
actual Riemannian H1 and recovers the raw metric energy exactly. -/
theorem exists_supported_riemannian_h1_recovery
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (o : M) (u : TensorH1Compl g 0 0) {a b : ℝ} (hab : a < b)
    (hsupp : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ closedBall o a → tensorH1ScalarLpNoncompact g u x = 0) :
    ∃ (f : ℕ → M →ᵇ ℝ) (K : ℕ → ℝ≥0) (_ : ∀ n, LipschitzWith (K n) (f n))
      (_ : ∀ n, HasCompactSupport (f n : M → ℝ))
      (_ : ∀ n, tsupport (f n : M → ℝ) ⊆ closedBall o b)
      (hf : ∀ n, MemLp (f n) 2 (riemannianVolumeMeasure I M g))
      (v : ℕ → TensorH1Compl g 0 0),
      (∀ n, tensorH1ScalarLpNoncompact g (v n) = (hf n).toLp (f n)) ∧
      Tendsto v atTop (𝓝 u) ∧
      Tendsto (fun n => lipschitzPreEnergy (riemannianVolumeMeasure I M g) (f n)) atTop
        (𝓝 (cheegerEnergy (riemannianVolumeMeasure I M g) (tensorH1ScalarLpNoncompact g u))) := by
  have hu : cheegerEnergy (riemannianVolumeMeasure I M g)
      (tensorH1ScalarLpNoncompact g u) ≠ (∞ : ℝ≥0∞) := by
    rw [cheegerEnergy_tensorH1ScalarLp_eq g hmetric]
    finiteness
  obtain ⟨f, K, hK, hc, hs, hf, hlim, hraw⟩ :=
    exists_cheegerEnergy_recovery_supported_closedBall o
      (tensorH1ScalarLpNoncompact g u) hu hab hsupp
  have hLip (n : ℕ) (x y : M) :
      edist (f n x) (f n y) ≤ (K n : ℝ≥0∞) * riemannianEDistOf g x y := by
    simpa only [hmetric] using hK n x y
  choose v hv using fun n => exists_tensorH1_of_compact_lipschitz g (hLip n) (hc n)
  have hclass (n : ℕ) : tensorH1ScalarLpNoncompact g (v n) = (hf n).toLp (f n) :=
    Lp.ext ((hv n).trans (hf n).coeFn_toLp.symm)
  have hE := tendsto_cheegerEnergy_of_lipschitz_recovery f K hK hf hlim hraw
  refine ⟨f, K, hK, hc, hs, hf, v, hclass, ?_, hraw⟩
  apply tendsto_tensorH1_of_scalar_energy_convergence g hmetric
  · simpa only [hclass] using hlim
  · simpa only [hclass] using hE
end RicciFlow.Analysis.Sobolev

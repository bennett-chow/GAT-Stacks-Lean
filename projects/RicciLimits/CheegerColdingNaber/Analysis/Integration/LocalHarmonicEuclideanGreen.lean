/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Integration.LocalHarmonicCrossGreen
import CheegerColdingNaber.Geometry.Metric.GradientEuclideanChain

/-! Local harmonic Green identities for arbitrary smooth Euclidean-coordinate weights. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An arbitrary smooth function of the full coordinate vector gives the
exact local harmonic identity with every ordinary partial derivative and
actual mixed-gradient coefficient. Only the tested scalar direction is harmonic. -/
theorem integral_euclidean_weight_gradFun_eq_of_harmonic
    (g : SmoothRiemannianMetric I M) {k : ℕ} {u φ : M → ℝ}
    {q : M → EuclideanSpace ℝ (Fin k)} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hq : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ q U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) {ψ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) :
    (∫ x, ψ (q x) * g.inner x (gradFun g u x) (gradFun g φ x)
      ∂riemannianVolumeMeasure I M g) =
      -∫ x, φ x * ∑ β, fderiv ℝ ψ (q x) (EuclideanSpace.single β 1) *
        g.inner x (gradFun g u x) (gradFun g (fun y => q y β) x)
        ∂riemannianVolumeMeasure I M g := by
  have heq := (integrable_weighted_cross_gradFun_and_local_harmonic_green
    g hU hu (hψ.contMDiff.comp_contMDiffOn hq) hharm hφ hφc hφU).2.2
  change (∫ x, ψ (q x) * g.inner x (gradFun g u x) (gradFun g φ x)
    ∂riemannianVolumeMeasure I M g) = _ at heq
  rw [heq]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    by_cases hx : x ∈ tsupport φ
    · rw [inner_gradFun_comp_euclidean_eq_sum g u q
        ((hq.contMDiffAt (hU.mem_nhds (hφU hx))).mdifferentiableAt (by simp))
        (hψ.differentiable (by simp) (q x))]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
end DifferentialGeometry

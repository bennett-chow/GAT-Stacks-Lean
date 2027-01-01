/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakLaplacianLocality

/-! # Local-to-global physical compact pairings -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every compact scalar test pairs a continuous physical function with the same native L2 row. -/
def scalarCompactPairingContract (g : SmoothRiemannianMetric I M)
    (v : M → ℝ) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) : Prop :=
  ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
    (∫ x, v x * φ x ∂riemannianVolumeMeasure I M g) =
      ∫ x, f x * φ x ∂riemannianVolumeMeasure I M g

/-- Local physical compact-test identities glue on an actual open neighborhood cover. -/
def scalarCompactPairingLocalizationProducer : Prop :=
  ∀ (g : SmoothRiemannianMetric I M) (U : M → Set M),
    (∀ x, IsOpen (U x)) → (∀ x, x ∈ U x) →
    ∀ v : M → ℝ, Continuous v →
    ∀ f : Lp ℝ 2 (riemannianVolumeMeasure I M g),
      (∀ x (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U x →
        (∫ y, v y * φ y ∂riemannianVolumeMeasure I M g) =
          ∫ y, f y * φ y ∂riemannianVolumeMeasure I M g) →
      scalarCompactPairingContract g v f

/-- An actual finite smooth partition extends local physical identities to every compact test. -/
theorem scalar_compact_pairing_localization (g : SmoothRiemannianMetric I M)
    (U : M → Set M) (hU : ∀ x, IsOpen (U x)) (hcover : ∀ x, x ∈ U x)
    (v : M → ℝ) (hv : Continuous v) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hlocal : ∀ x (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U x →
        (∫ y, v y * φ y ∂riemannianVolumeMeasure I M g) =
          ∫ y, f y * φ y ∂riemannianVolumeMeasure I M g) :
    scalarCompactPairingContract g v f := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  intro φ hφ hφc
  obtain ⟨s, ψ, hψ, hsum, hdata⟩ :=
    scalarWeakLaplacianOn_finite_localization g univ U (fun x _ => hU x)
      (fun x _ => hcover x) φ hφ hφc (subset_univ _)
  have hi (i : M) (hi : i ∈ s) :
      Integrable (fun x => v x * ψ i x) (riemannianVolumeMeasure I M g) :=
    (hv.mul (hψ i hi).2.1.continuous).integrable_of_hasCompactSupport (hψ i hi).2.2.1.mul_left
  calc
    (∫ x, v x * φ x ∂riemannianVolumeMeasure I M g) =
        ∑ i ∈ s, ∫ x, v x * ψ i x ∂riemannianVolumeMeasure I M g := by
      simp_rw [hsum, Finset.mul_sum]
      exact integral_finsetSum s hi
    _ = ∑ i ∈ s, ∫ x, f x * ψ i x ∂riemannianVolumeMeasure I M g := by
      apply Finset.sum_congr rfl
      intro i hi'
      exact hlocal i (ψ i) (hψ i hi').2.1 (hψ i hi').2.2.1 (hψ i hi').2.2.2
    _ = ∫ x, f x * φ x ∂riemannianVolumeMeasure I M g := (hdata 0 f).2.2.symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end

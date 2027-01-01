/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarCompactPairingLocalization

/-! # Physical identification from compact scalar tests -/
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

/-- The physical scalar function is the actual representative of the specified native L2 class. -/
def scalarCompactPairingIdentificationContract (g : SmoothRiemannianMetric I M)
    (v : M → ℝ) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) : Prop :=
  (v =ᵐ[riemannianVolumeMeasure I M g] f) ∧
    ∃ hv : MemLp v 2 (riemannianVolumeMeasure I M g), hv.toLp v = f

/-- Actual compact-test density identifies the continuous compact physical representative. -/
def scalarCompactPairingIdentificationProducer : Prop :=
  ∀ (g : SmoothRiemannianMetric I M) (v : M → ℝ), Continuous v → HasCompactSupport v →
    ∀ f : Lp ℝ 2 (riemannianVolumeMeasure I M g),
      scalarCompactPairingContract g v f → scalarCompactPairingIdentificationContract g v f

/-- Compact smooth test density identifies the physical function with the native scalar class. -/
theorem scalar_compact_pairing_identification (g : SmoothRiemannianMetric I M)
    (v : M → ℝ) (hv : Continuous v) (hvc : HasCompactSupport v)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (htest : scalarCompactPairingContract g v f) :
    scalarCompactPairingIdentificationContract g v f := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hvL : MemLp v 2 μ := hv.memLp_of_hasCompactSupport hvc
  let vL : Lp ℝ 2 μ := hvL.toLp v
  have hae : vL =ᵐ[μ] f := by
    have he := scalarL2_ae_eq_on_of_compact_tests g univ isOpen_univ vL f
    simp only [Measure.restrict_univ] at he
    apply he
    intro φ hφ hφc _hφs
    calc
      (∫ x, vL x * φ x ∂μ) = ∫ x, v x * φ x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hvL.coeFn_toLp] with x hx
        rw [hx]
      _ = ∫ x, f x * φ x ∂μ := htest φ hφ hφc
  exact ⟨hvL.coeFn_toLp.symm.trans hae, hvL, Lp.ext hae⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end

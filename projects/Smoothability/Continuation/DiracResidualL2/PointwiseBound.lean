import Smoothability.Topology.TangentSpinorL2

/-! Pointwise original Hermitian bounds control the original integrated spinor norm. -/

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff

namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (s : TangentSpinLift I M)

local notation "S" => Fin 4 → ℂ

private local instance pointwiseSpinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance pointwiseSpinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance pointwiseSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance pointwiseSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance pointwiseSpinorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
private local instance pointwiseSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- A pointwise energy bound gives the squared original `L2` bound against the actual
metric volume. The bound may be any real number; no replacement fiber norm is used. -/
theorem norm_spinorL2Embedding_sq_le_of_pointwise (ψ : s.SmoothSpinorL2) (A : ℝ)
    (hA : ∀ x, (s.spinorHermitianFiber x (s.toSpinorSection ψ x)
      (s.toSpinorSection ψ x)).re ≤ A) :
    ‖s.spinorL2Embedding ψ‖ ^ 2 ≤ A * (s.metricVolume univ).toReal := by
  rw [s.norm_spinorL2Embedding_sq]
  calc
    _ ≤ ∫ _ : M, A ∂s.metricVolume := integral_mono
      (s.integrable_spinorHermitianFiber _ _
        (s.toSpinorSection ψ).contMDiff (s.toSpinorSection ψ).contMDiff).re
      (integrable_const A) hA
    _ = A * (s.metricVolume univ).toReal := by
      rw [integral_const, smul_eq_mul, mul_comm]
      rfl

/-- The corresponding original `L2` norm bound for the same smooth section. -/
theorem norm_spinorL2Embedding_le_sqrt_of_pointwise (ψ : s.SmoothSpinorL2) (A : ℝ)
    (hA : ∀ x, (s.spinorHermitianFiber x (s.toSpinorSection ψ x)
      (s.toSpinorSection ψ x)).re ≤ A) :
    ‖s.spinorL2Embedding ψ‖ ≤ Real.sqrt (A * (s.metricVolume univ).toReal) :=
  Real.le_sqrt_of_sq_le (s.norm_spinorL2Embedding_sq_le_of_pointwise ψ A hA)

end Smoothability.TangentSpinLift

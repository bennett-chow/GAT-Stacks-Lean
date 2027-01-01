/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.ScalarGradientLp
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactTensorH1Scalar
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactTensorH1Norm
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularTensorVariational
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic

/-! Smooth zero-preserving scalar compositions in the actual annular test space. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual scalar composition as a compact smooth tensor with the canonical H1 norm. -/
def scalarTensorSmoothComp (g : SmoothRiemannianMetric I M)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0)
    (S : SmoothCcTensorH1 g 0 0) : SmoothCcTensorH1 g 0 0 :=
  ⟨SmoothCcTensor.ofScalar g ⟨⟨fun x => φ (TensorRSField.scalar0 S.toCcTensor.toSection x),
    hφ.contMDiff.comp (TensorRSField.scalar0_smooth S.toCcTensor.toSection)⟩,
    (SmoothCcTensor.hasCompactSupport_scalar0 g S.toCcTensor).comp_left hφ0⟩⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] theorem scalarTensorSmoothComp_scalar (g : SmoothRiemannianMetric I M)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0)
    (S : SmoothCcTensorH1 g 0 0) :
    TensorRSField.scalar0 (scalarTensorSmoothComp g φ hφ hφ0 S).toCcTensor.toSection =
      fun x => φ (TensorRSField.scalar0 S.toCcTensor.toSection x) :=
  SmoothCcTensor.scalar0_ofScalar g _

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- Composition preserves the actual annular test conditions. -/
theorem scalarTensorSmoothComp_mem_annular (g : SmoothRiemannianMetric I M)
    (o : M) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0)
    {S : SmoothCcTensorH1 g 0 0} (hS : S ∈ annularTensorTests g o) :
    scalarTensorSmoothComp g φ hφ hφ0 S ∈ annularTensorTests g o := by
  change Function.support _ ⊆ _ ∧ EqOn _ _ _
  rw [scalarTensorSmoothComp_scalar]
  constructor
  · intro x hx
    apply hS.1
    intro hz
    exact hx (by dsimp only; rw [hz, hφ0])
  · intro x hx
    dsimp only
    rw [hS.2 hx, hφ0]

/-- Scalar composition agrees with the canonical Lipschitz map on L2. -/
theorem scalarTensorSmoothComp_scalarLp (g : SmoothRiemannianMetric I M)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0)
    {L : ℝ≥0} (hL : LipschitzWith L φ) (S : SmoothCcTensorH1 g 0 0) :
    tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0
      (scalarTensorSmoothComp g φ hφ hφ0 S)) =
      hL.compLp hφ0 (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 S)) := by
  apply Lp.ext
  rw [tensorH1ScalarLpNoncompact_smooth, tensorH1ScalarLpNoncompact_smooth]
  filter_upwards [MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g
    (scalarTensorSmoothComp g φ hφ hφ0 S).toCcTensor 2),
    hL.coeFn_compLp hφ0 ((SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).toLp _),
    MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2)] with x hx hy hz
  rw [hx, hy, Function.comp_apply, hz, scalarTensorSmoothComp_scalar]

/-- A smooth L-Lipschitz normal composition has the expected actual gradient bound. -/
theorem scalarTensorSmoothComp_derivative_norm_le [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : φ 0 = 0) {L : ℝ≥0} (hL : LipschitzWith L φ)
    (S : SmoothCcTensorH1 g 0 0) :
    ‖covGrad g 0 0 (scalarTensorSmoothComp g φ hφ hφ0 S).toCcTensor‖ ≤
      L * ‖covGrad g 0 0 S.toCcTensor‖ := by
  let f := TensorRSField.scalar0 S.toCcTensor.toSection
  let T := scalarTensorSmoothComp g φ hφ hφ0 S
  have hf := TensorRSField.scalar0_smooth S.toCcTensor.toSection
  have hT := TensorRSField.scalar0_smooth T.toCcTensor.toSection
  let N : M → ℝ := fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))
  have hb (x : M) : Real.sqrt (g.inner x
      (gradFun g (TensorRSField.scalar0 T.toCcTensor.toSection) x)
      (gradFun g (TensorRSField.scalar0 T.toCcTensor.toSection) x)) ≤ (L : ℝ) * N x := by
    rw [scalarTensorSmoothComp_scalar,
      gradFun_comp g ((hφ.differentiable (by simp)) (f x))
        (hf.mdifferentiable (by simp) x)]
    have heq : g.inner x (deriv φ (f x) • gradFun g f x)
        (deriv φ (f x) • gradFun g f x) =
        (deriv φ (f x)) ^ 2 * g.inner x (gradFun g f x) (gradFun g f x) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have hd : |deriv φ (f x)| ≤ (L : ℝ) := by
      simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz hL (x₀ := f x))
    exact mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)
  have hm := memLp_metric_grad_of_compactSupport g hT
    (SmoothCcTensor.hasCompactSupport_scalar0 g T.toCcTensor) 2
  have h := eLpNorm_mono_real (p := 2) hm.aestronglyMeasurable (fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hb x)
  change eLpNorm _ 2 _ ≤ eLpNorm ((L : ℝ) • N) 2 _ at h
  rw [scalar_grad_eLpNorm_eq_covGrad_norm g T.toCcTensor, eLpNorm_const_smul,
    scalar_grad_eLpNorm_eq_covGrad_norm g S.toCcTensor] at h
  have hnorm : ‖(L : ℝ)‖ₑ = ENNReal.ofReal (L : ℝ) := by
    exact Real.enorm_eq_ofReal L.coe_nonneg
  rw [hnorm, ← ENNReal.ofReal_mul L.coe_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

import Mathlib.Tactic.Linter
import IndexTheory.Analysis.TensorCovariantContraction
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.NormBridge
import IndexTheory.Connection.ConnectionLaplacianScalarProduct
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Scalar

/-! # Scalar cutoff commutators of Laplace-type tensor operators

The sign is fixed by the convention `L = K - rawTensorConnLapSmooth`:
`[L, χ] = -(Δχ) id - 2 ∇_(grad χ)`. Thus applying `L` once more to
the cutoff residual requires only the input tensor's first three derivatives.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.TensorRSNabla DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral DifferentialGeometry.Analysis.Elliptic
open scoped Manifold ContDiff Topology

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [CompactSpace M] in
/-- The actual tensor connection Laplacian obeys the scalar product rule, with
the first-order term expressed by contraction of the canonical covariant gradient. -/
theorem rawTensorConnLapSmooth_scalarSmul_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (χ : C^∞⟮I, M; ℝ⟯)
    (S : SmoothCcTensor g r s) (x : M) :
    (rawTensorConnLapSmooth g r s (scalarSmul g r s χ S)).toSection x =
      χ x • (rawTensorConnLapSmooth g r s S).toSection x +
      (2 : ℝ) • contractCovariant r s x (gradientFun g χ x)
        ((covGrad g r s S).toSection x) +
      laplacian (LeviCivita g) g χ x • S.toSection x := by
  let hR : Bundle.RiemannianBundle (fun y : M => TensorRSSpace r s I y) :=
    tensorRSRiemannianBundle g r s
  let : ∀ y : M, NormedAddCommGroup (TensorRSSpace r s I y) := fun y =>
    (hR.g.toCore y).toNormedAddCommGroupOfTopology
      (hR.g.continuousAt y) (hR.g.isVonNBounded y)
  let : ∀ y : M, NormedSpace ℝ (TensorRSSpace r s I y) := fun y =>
    (hR.g.toCore y).toNormedSpaceOfTopology
      (hR.g.continuousAt y) (hR.g.isVonNBounded y)
  rw [rawTensorConnLapSmooth_toSection_apply, rawTensorConnLapSmooth_toSection_apply]
  change rawBundleConnLap g (tensorRSCovariantDerivative I M r s (LeviCivita g))
      (fun y => χ y • S.toSection y) x =
    χ x • rawBundleConnLap g (tensorRSCovariantDerivative I M r s (LeviCivita g))
      (fun y => S.toSection y) x +
    (2 : ℝ) • contractCovariant r s x (gradientFun g χ x)
      ((covGrad g r s S).toSection x) +
    laplacian (LeviCivita g) g χ x • S.toSection x
  have hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => χ y) x :=
    χ.contMDiff.contMDiffAt.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
  have hS : ContMDiffAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) 2
      (fun y => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (S.toSection y)) x :=
    S.toSection.contMDiff.contMDiffAt.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
  rw [rawBundleConnLap_smul (F := TensorRSModel r s ℝ E)
    (V := fun y : M => TensorRSSpace r s I y) g
    (tensorRSCovariantDerivative I M r s (LeviCivita g)) hf hS,
    contractCovariant_covGrad]
  simp only [tensorCovDerivAt, ContinuousLinearEquiv.symm_apply_apply]

/-- The commutator of any Laplace-type tensor operator with a fixed smooth scalar
function is first order. The coefficient fields are derived from that function
and the metric, uniformly for every zeroth-order field and input tensor. -/
theorem exists_laplaceType_scalar_commutator_coefficients
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (χ : C^∞⟮I, M; ℝ⟯) :
    ∃ (Q₀ : HomTensorRSField (E := E) (M := M) r s s I)
      (Q₁ : HomTensorRSField (E := E) (M := M) r (s + 1) s I),
      ∀ (K : HomTensorRSField (E := E) (M := M) r s s I) (S : SmoothCcTensor g r s),
        (homTensorRSFieldApply g r s s K (scalarSmul g r s χ S) -
            rawTensorConnLapSmooth g r s (scalarSmul g r s χ S)) -
          scalarSmul g r s χ
            (homTensorRSFieldApply g r s s K S - rawTensorConnLapSmooth g r s S) =
        homTensorRSFieldApply g r s s Q₀ S +
          homTensorRSFieldApply g r (s + 1) s Q₁ (covGrad g r s S) := by
  let a : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => -laplacian (LeviCivita g) g χ x,
      (contMDiff_laplacian_leviCivita g χ.contMDiff).neg⟩
  let X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨gradientFun g χ, gradientFun_smooth g χ.contMDiff⟩
  let Q₀ : HomTensorRSField (E := E) (M := M) r s s I :=
    ⟨fun x => a x • (ContinuousLinearMap.id ℝ (TensorRSSpace r s I x)),
      Realization.contMDiff_clm_section_of_pointwise (I := I) (M := M)
        (V₁ := fun x : M => TensorRSSpace r s I x)
        (V₂ := fun x : M => TensorRSSpace r s I x)
        (φ := fun x => a x • (ContinuousLinearMap.id ℝ (TensorRSSpace r s I x)))
        (fun Y => a.contMDiff.smul_section Y.contMDiff)⟩
  let Q₁ : HomTensorRSField (E := E) (M := M) r (s + 1) s I :=
    (-2 : ℝ) • contractCovariantHomField r s X
  have hQ₀ (x : M) (v : TensorRSSpace r s I x) :
      Q₀ x v = -laplacian (LeviCivita g) g χ x • v := rfl
  have hQ₁ (x : M) (v : TensorRSSpace r (s + 1) I x) :
      Q₁ x v = (-2 : ℝ) • contractCovariant r s x (gradientFun g χ x) v := rfl
  refine ⟨Q₀, Q₁, fun K S => ?_⟩
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  change ((K x) (χ x • S.toSection x) -
      (rawTensorConnLapSmooth g r s (scalarSmul g r s χ S)).toSection x) -
      χ x • ((K x) (S.toSection x) - (rawTensorConnLapSmooth g r s S).toSection x) =
    Q₀ x (S.toSection x) + Q₁ x ((covGrad g r s S).toSection x)
  rw [map_smul, rawTensorConnLapSmooth_scalarSmul_apply, hQ₀, hQ₁]
  module

end IndexTheory.Analysis

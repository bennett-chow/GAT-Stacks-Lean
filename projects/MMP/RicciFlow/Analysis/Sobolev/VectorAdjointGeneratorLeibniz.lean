/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorAdjointCompactGenerator
import DifferentialGeometry.Geometry.Connection.Laplacian.Trivial

/-! # The literal tensor and vector adjoint generator product rule -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry CovariantDerivative
open scoped Manifold ContDiff Topology InnerProductSpace BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.TensorMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M]

/-- The scalar principal part and intrinsic first-order term of the actual tensor Laplacian. -/
def tensorRoughLaplacianLeibnizContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (r s : ℕ) (f : M → ℝ) (_hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (T : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (x : M),
    rawTensorConnLap g r s (fun y => f y • T y) x =
      f x • rawTensorConnLap g r s (fun y => T y) x +
      laplacian (LeviCivita g) g f x • T x +
      (2 : ℝ) • (TensorRSNabla.tensorRSCovariantDerivative I M r s
        (LeviCivita g)).toFun (fun y => T y) x (gradientFun g f x)

/-- The literal compact tangent generator has the same scalar principal part. -/
def vectorAdjointGeneratorLeibnizContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) (x : M),
    let T := compactTangentTensorEquiv g X
    let Tf := compactTangentTensorEquiv g (compactTangentMul f hf X);
    -vectorReconstructionAt x (rawTensorConnLap g 1 0 (fun y => Tf.toSection y) x) +
        ricciSharp g x ((compactTangentMul f hf X).val x) +
        metricScalarAt g x • (compactTangentMul f hf X).val x =
      f x • (-vectorReconstructionAt x
          (rawTensorConnLap g 1 0 (fun y => T.toSection y) x) +
        ricciSharp g x (X.val x) + metricScalarAt g x • X.val x) -
      laplacian (LeviCivita g) g f x • X.val x -
      (2 : ℝ) • vectorReconstructionAt x
        ((TensorRSNabla.tensorRSCovariantDerivative I M 1 0 (LeviCivita g)).toFun
          (fun y => T.toSection y) x (gradientFun g f x))


private lemma tensor_cov_smul (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (T : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (x : M) (v : TangentSpace I x) :
    (TensorRSNabla.tensorRSCovariantDerivative I M r s (LeviCivita g))
      (fun y => f y • T y) x v =
      f x • (TensorRSNabla.tensorRSCovariantDerivative I M r s (LeviCivita g))
        (fun y => T y) x v + mvfderiv I f x v • T x := by
  let cov := TensorRSNabla.tensorRSCovariantDerivative I M r s (LeviCivita g)
  change cov (f • (fun y => T y)) x v = _
  rw [cov.isCovariantDerivativeOnUniv.leibniz T.mdifferentiableAt
    (hf.mdifferentiableAt (by simp))]
  rfl

private lemma tensor_cov_second_smul (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (T : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    let cov := TensorRSNabla.tensorRSCovariantDerivative I M r s (LeviCivita g)
    cov (covApply cov (fun y => Z y) (fun y => f y • T y)) x (Z x) =
      f x • cov (covApply cov (fun y => Z y) (fun y => T y)) x (Z x) +
      mvfderiv I f x (Z x) • cov (fun y => T y) x (Z x) +
      mvfderiv I f x (Z x) • cov (fun y => T y) x (Z x) +
      mvfderiv I (fun y => mvfderiv I f y (Z y)) x (Z x) • T x := by
  intro cov
  have hD : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y
        (covApply cov (fun z => Z z) (fun z => T z) y)) :=
    contMDiffOn_univ.mp (covApply_contMDiffOn (cov := cov) Z.contMDiff
      (by simpa using T.contMDiff))
  let DT : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯ :=
    ⟨covApply cov (fun y => Z y) (fun y => T y), hD⟩
  let df : M → ℝ := fun y => mvfderiv I f y (Z y)
  have hdf : ContMDiff I 𝓘(ℝ) ∞ df := fun y =>
    mvfderiv_apply_contMDiffAt_of_section (hf y) (Z.contMDiff y)
  have he : covApply cov (fun y => Z y) (fun y => f y • T y) =
      f • (fun y => DT y) + df • (fun y => T y) := by
    funext y
    exact tensor_cov_smul g r s f hf T y (Z y)
  rw [he, cov.isCovariantDerivativeOnUniv.add
    ((hf.smul_section DT.contMDiff).mdifferentiableAt (by simp))
    ((hdf.smul_section T.contMDiff).mdifferentiableAt (by simp))]
  change cov (fun y => f y • DT y) x (Z x) +
    cov (fun y => df y • T y) x (Z x) = _
  rw [tensor_cov_smul g r s f hf DT, tensor_cov_smul g r s df hdf T]
  exact (add_assoc _ _ _).symm

omit [I.Boundaryless] [T2Space M] in
private lemma gradient_frame_sum (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
      mvfderiv I f x (smoothOrthoFrame g x i x) • smoothOrthoFrame g x i x) =
        gradientFun g f x := by
  classical
  let b := smoothOrthoFrameBasis g x
  have ho (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    simpa only [b, smoothOrthoFrameBasis_apply] using
      smoothOrthoFrame_orthonormal_at_center g x i j
  have hc (i) : b.repr (gradientFun g f x) i = mvfderiv I f x (b i) := by
    have h := congrArg (g.inner x (b i)) (b.sum_repr (gradientFun g f x))
    simpa only [map_sum, map_smul, smul_eq_mul, ho, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, g.symm,
      inner_gradientFun] using h
  simpa only [hc, b, smoothOrthoFrameBasis_apply] using b.sum_repr (gradientFun g f x)

/-- The actual tensor connection Laplacian product rule, including dimension zero. -/
theorem tensor_rough_laplacian_leibniz (g : SmoothRiemannianMetric I M) :
    tensorRoughLaplacianLeibnizContract g := by
  intro r s f hf T x
  classical
  let cov := TensorRSNabla.tensorRSCovariantDerivative I M r s (LeviCivita g)
  let frame := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i
  have hterm (i : Fin (Module.finrank ℝ E)) :
      cov (covApply cov (frame i) (fun y => f y • T y)) x (frame i x) -
        cov (fun y => f y • T y) x (LeviCivita g (frame i) x (frame i x)) =
      f x • (cov (covApply cov (frame i) (fun y => T y)) x (frame i x) -
        cov (fun y => T y) x (LeviCivita g (frame i) x (frame i x))) +
      (mvfderiv I (fun y => mvfderiv I f y (frame i y)) x (frame i x) -
        mvfderiv I f x (LeviCivita g (frame i) x (frame i x))) • T x +
      (2 : ℝ) • (mvfderiv I f x (frame i x) • cov (fun y => T y) x (frame i x)) := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨frame i, smoothOrthoFrame_smooth g x i⟩
    have hh := tensor_cov_second_smul g r s f hf T Z x
    change cov (covApply cov (frame i) (fun y => f y • T y)) x (frame i x) = _ at hh
    rw [hh, tensor_cov_smul g r s f hf T]
    dsimp only [cov, Z, ContMDiffSection.coeFn_mk]
    simp only [smul_sub, sub_smul, two_smul]
    abel
  have hscalar :
      (∑ i : Fin (Module.finrank ℝ E),
        (mvfderiv I (fun y => mvfderiv I f y (frame i y)) x (frame i x) -
          mvfderiv I f x (LeviCivita g (frame i) x (frame i x)))) =
        laplacian (LeviCivita g) g f x :=
    rawBundleConnLap_trivial_eq_laplacian g (hf.contMDiffAt.of_le (by simp))
  have hcross : (∑ i : Fin (Module.finrank ℝ E),
      mvfderiv I f x (frame i x) • cov (fun y => T y) x (frame i x)) =
        cov (fun y => T y) x (gradientFun g f x) := by
    rw [← gradient_frame_sum g f x, map_sum]
    simp only [map_smul, frame]
  change (∑ i : Fin (Module.finrank ℝ E),
    (cov (covApply cov (frame i) (fun y => f y • T y)) x (frame i x) -
      cov (fun y => f y • T y) x (LeviCivita g (frame i) x (frame i x)))) = _
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← Finset.sum_smul, ← Finset.smul_sum, hscalar, hcross]
  rfl

/-- The literal compact tangent adjoint generator has the intrinsic scalar product rule. -/
theorem vector_adjoint_generator_leibniz (g : SmoothRiemannianMetric I M) :
    vectorAdjointGeneratorLeibnizContract g := by
  intro f hf X x T Tf
  have he : (fun y => Tf.toSection y) = fun y => f y • T.toSection y := by
    funext y
    change vectorEvaluationEquiv y (f y • X.val y) =
      f y • vectorEvaluationEquiv y (X.val y)
    exact map_smul _ _ _
  have hprod := tensor_rough_laplacian_leibniz g 1 0 f hf T.toSection x
  rw [he, hprod, map_add, map_add, map_smul, map_smul, map_smul]
  have hx : vectorReconstructionAt x (T.toSection x) = X.val x :=
    (vectorEvaluationEquiv x).symm_apply_apply (X.val x)
  rw [hx]
  change -(_ + _ + _) + ricciSharp g x (f x • X.val x) +
    metricScalarAt g x • (f x • X.val x) = _
  rw [map_smul]
  simp only [smul_add, smul_neg, smul_comm (metricScalarAt g x) (f x)]
  abel

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end

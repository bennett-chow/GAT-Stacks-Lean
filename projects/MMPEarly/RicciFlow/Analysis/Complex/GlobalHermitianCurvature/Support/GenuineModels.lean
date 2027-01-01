/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.OriginalContract
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.NativeContract

/-! Full genuine SOURCE model contracts. All metrics/maps below are fixed actual
models; none assumes a target curvature identity or a supplied curvature form. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry

namespace HermitianCurvatureModels
/-- The original one-dimensional complex model. -/
abbrev Z := Model 1
/-- The actual trivial complex line bundle on the model. -/
abbrev L := Bundle.Trivial Z ℂ

/-- The nonconstant squared-norm Gaussian potential. -/
def q (z : Z) : ℝ := ‖z‖^2

/-- Smoothness of the actual Gaussian potential. -/
theorem q_smooth : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,ℝ) ∞ q :=
  (contDiff_id.norm_sq ℂ).contMDiff

/-- The actual metric with exponential affine Gaussian weight. -/
def weightMetric (a b : ℝ) : LineMetric (E := Z) (V := L) :=
  expWeightedLineMetric (fun z => a * q z + b)
    ((contDiff_const.mul q_smooth.contDiff).add contDiff_const).contMDiff

/-- The quotient weight determined by the varying exponential factor map. -/
def factorWeight (m : ℕ) (z : Z) : ℝ :=
  ((3 : ℝ) * m - 2) * q z + ((m : ℝ) - 1) - 2 * (z 0).re

/-- Smoothness of the explicit quotient weight. -/
theorem factorWeight_smooth (m : ℕ) : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,ℝ) ∞ (factorWeight m) := by
  apply ContDiff.contMDiff
  unfold factorWeight
  have hq := q_smooth.contDiff
  have hr : ContDiff ℝ ∞ (fun z : Z => (z 0).re) :=
    Complex.reCLM.contDiff.comp (contDiff_piLp_apply 2)
  fun_prop

/-- The actual smooth quotient-weight metric. -/
def factorMetric (m : ℕ) : LineMetric (E := Z) (V := L) :=
  expWeightedLineMetric (factorWeight m) (factorWeight_smooth m)

/-- The ramified holomorphic squaring map on the original model. -/
def squareMap (z : Z) : Z := WithLp.toLp 2 (fun i => (z i)^2)

/-- Holomorphic smoothness of the ramified squaring map. -/
theorem squareMap_holomorphic : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,Z) ∞ squareMap := by
  apply ContDiff.contMDiff
  unfold squareMap
  fun_prop

/-- The actual Gaussian metric pulled back by the square map. -/
def pulledWeightMetric : LineMetric (E := Z) (V := L) :=
  expWeightedLineMetric (q ∘ squareMap)
    (q_smooth.comp (fun z =>
      (contMDiffOn_restrict_scalars squareMap_holomorphic.contMDiffOn).contMDiffAt
        (Set.mem_univ z |> isOpen_univ.mem_nhds)))

/-- The coordinate map is the original tensor-power ring equivalence. -/
def powerCoordinate (m : ℕ) (z : Z) : GlobalHermitianTensorPower.PowerFiber (V := L) m z ≃ₗ[ℂ] ℂ :=
  (PiTensorProduct.constantBaseRingEquiv (Fin m) ℂ).toLinearEquiv

/-- Genuine nonconstant holomorphic factor map on the original algebraic fibres. -/
def factorMap (m : ℕ) (z : Z) :
    (L z ⊗[ℂ] L z) ≃ₗ[ℂ] GlobalHermitianTensorPower.PowerFiber (V := L) m z :=
  (TensorProduct.lid ℂ ℂ).trans
    ((ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ)
      (Units.mk0 (Complex.exp (z 0)) (Complex.exp_ne_zero _))).toLinearEquiv.trans
      (powerCoordinate m z).symm)
end HermitianCurvatureModels

namespace HermitianLineCurvatureOriginal
open HermitianCurvatureModels
universe uE uM
/-- Nonconstant Gaussian metric, nonzero curvature, and a varying exp(z) frame. -/
def GaussianModel : Prop :=
  ∃ R : DifferentialForm 𝓘(ℝ,Z) Z 2,
    CurvatureLaw (weightMetric 1 0) R ∧
    (∀ z, R z = ddC q z) ∧
    (∀ z v, R z ![v, complexJ 1 v] = 2 * ‖v‖^2) ∧
    (∀ z (v : Z), v ≠ 0 → 0 < R z ![v, complexJ 1 v]) ∧
    (∀ z, ddC (fun y => -Real.log ((weightMetric 1 0).inner y
      (Complex.exp (y 0)) (Complex.exp (y 0)))) z = R z)

/-- Different nonconstant weights give a genuine native binary tensor metric. -/
def BinaryModel : Prop :=
  letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  letI (x : Z) : TopologicalSpace (L x ⊗[ℂ] L x) :=
    Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ L L x
  letI : TopologicalSpace
      (TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x)) :=
    Bundle.TensorProduct.tensorTotalSpaceTop
      (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
  letI : FiberBundle (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x) :=
    Bundle.TensorProduct.fiberBundle
      (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
  letI : VectorBundle ℂ (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x) :=
    Bundle.TensorProduct.vectorBundle
      (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
  letI : ContMDiffVectorBundle ∞ (ℂ ⊗[ℂ] ℂ)
      (fun x : Z => L x ⊗[ℂ] L x) 𝓘(ℂ, Z) :=
    (Bundle.TensorProduct.vectorPrebundle
      (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ)
      (E₁ := L) (E₂ := L)).contMDiffVectorBundle 𝓘(ℂ, Z)
  ∃ realBundle : VectorBundle ℝ (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x),
  letI := realBundle
  ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Z) ∞
      (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x),
  ∃ R : DifferentialForm 𝓘(ℝ,Z) Z 2,
    CurvatureLaw g R ∧ Hermitian g ∧
    (∀ z v v' w w', complexPair (g.inner z) (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
      complexPair ((weightMetric 1 0).inner z) v v' *
        complexPair ((weightMetric 2 1).inner z) w w') ∧
    (∀ z, R z = (3 : ℝ) • ddC q z) ∧
    (∀ z, g.inner z ((1 : ℂ) ⊗ₜ[ℂ] 1) ((Complex.I : ℂ) ⊗ₜ[ℂ] Complex.I) =
      -Real.exp (-(3*q z+1)))

/-- All actual degrees and the fixed geometry-first metric system. -/
def PowerModel : Prop :=
  ∃ R : ℕ → DifferentialForm 𝓘(ℝ,Z) Z 2,
    (∀ m, let G := sharedPowerGeometry (E := Z) (V := L) m
      letI (x : Z) := G.fiberTop x
      letI := G.totalTop
      letI (x : Z) := G.addTop x
      letI (x : Z) := G.complexScalar x
      letI (x : Z) := G.realScalar x
      letI (x : Z) := G.t2 x
      letI := G.fiberBundle
      letI := G.complexBundle
      letI := G.realBundle
      letI := G.complexSmooth
      letI := G.realSmooth
      CurvatureLaw (canonicalPowerMetric m (weightMetric 1 0)
        (expWeightedLineMetric_hermitian _ _)) (R m)) ∧
    (∀ m z, R m z = (m : ℝ) • ddC q z) ∧ R 0 = 0 ∧
    (∀ m z v, R m z ![v,complexJ 1 v] = 2 * m * ‖v‖^2)

/-- Nonconstant scaling and prescribed positive roots with nonzero curvature. -/
def ScaleRootModel : Prop :=
  (∃ R S : DifferentialForm 𝓘(ℝ,Z) Z 2,
    CurvatureLaw (weightMetric 1 0) R ∧ CurvatureLaw (weightMetric (-1) 0) S ∧
    (∀ z v w, (weightMetric (-1) 0).inner z v w =
      Real.exp (2*q z) * (weightMetric 1 0).inner z v w) ∧
    (∀ z, S z = -ddC q z) ∧ S = -R) ∧
  (∀ m : ℕ, 0 < m →
    ∃ R : DifferentialForm 𝓘(ℝ,Z) Z 2,
      CurvatureLaw (weightMetric (1/(m : ℝ)) (1/(m : ℝ))) R ∧
      (∀ z (v w : Fin m → ℂ), complexPair ((weightMetric 1 1).inner z)
        (∏ i : Fin m, v i) (∏ i : Fin m, w i) =
        ∏ i : Fin m, complexPair ((weightMetric (1/(m : ℝ)) (1/(m : ℝ))).inner z)
          (v i) (w i)) ∧
      (∀ z, (m : ℝ) • R z = ddC q z))

/-- Both directions of the actual nonconstant factor total-space map are outputs. -/
def FactorMapSmooth : Prop :=
  ∀ m : ℕ, 0 < m →
    let G := sharedPowerGeometry (E := Z) (V := L) m
    letI (x : Z) := G.fiberTop x
    letI := G.totalTop
    letI (x : Z) := G.addTop x
    letI (x : Z) := G.complexScalar x
    letI (x : Z) := G.realScalar x
    letI (x : Z) := G.t2 x
    letI := G.fiberBundle
    letI := G.complexBundle
    letI := G.realBundle
    letI := G.complexSmooth
    letI := G.realSmooth
    letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
      DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
    letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
      DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
    letI (x : Z) : TopologicalSpace (L x ⊗[ℂ] L x) :=
      Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ L L x
    letI : TopologicalSpace
        (TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x)) :=
      Bundle.TensorProduct.tensorTotalSpaceTop
        (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
    letI : FiberBundle (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x) :=
      Bundle.TensorProduct.fiberBundle
        (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
    letI : VectorBundle ℂ (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x) :=
      Bundle.TensorProduct.vectorBundle
        (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
    letI : ContMDiffVectorBundle ∞ (ℂ ⊗[ℂ] ℂ)
        (fun x : Z => L x ⊗[ℂ] L x) 𝓘(ℂ, Z) :=
      (Bundle.TensorProduct.vectorPrebundle
        (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ)
        (E₁ := L) (E₂ := L)).contMDiffVectorBundle 𝓘(ℂ, Z)
    ∃ Φ : ∀ z, (L z ⊗[ℂ] L z) ≃L[ℂ] GlobalHermitianTensorPower.PowerFiber (V := L) m z,
      (∀ z, (Φ z).toLinearEquiv = factorMap m z) ∧
      ContMDiff ((𝓘(ℂ,Z)).prod 𝓘(ℂ,ℂ ⊗[ℂ] ℂ))
        ((𝓘(ℂ,Z)).prod 𝓘(ℂ,ℂ)) ∞
        (fun a : TotalSpace (ℂ ⊗[ℂ] ℂ) (fun z => L z ⊗[ℂ] L z) =>
          TotalSpace.mk' ℂ a.proj (Φ a.proj a.2)) ∧
      ContMDiff ((𝓘(ℂ,Z)).prod 𝓘(ℂ,ℂ))
        ((𝓘(ℂ,Z)).prod 𝓘(ℂ,ℂ ⊗[ℂ] ℂ)) ∞
        (fun a : TotalSpace ℂ (GlobalHermitianTensorPower.PowerFiber (V := L) m) =>
          TotalSpace.mk' (E := fun z => L z ⊗[ℂ] L z)
            (ℂ ⊗[ℂ] ℂ) a.proj ((Φ a.proj).symm a.2))

/-- Nonconstant exp(z) factor map, actual original pairings and quotient curvature.
The SOURCE proof plan transports the displayed algebraic map through the already
constructed native power/binary charts to prove both total-space smoothness laws. -/
def FactorModel : Prop :=
  FactorMapSmooth ∧
  ∀ m : ℕ, 0 < m →
    ∃ RA RF RH : DifferentialForm 𝓘(ℝ,Z) Z 2,
      CurvatureLaw (factorMetric m) RA ∧ CurvatureLaw (weightMetric 2 1) RF ∧
      CurvatureLaw (weightMetric 3 1) RH ∧ RA + RF = (m : ℝ) • RH ∧
      (∀ z, RA z = ((3 : ℝ)*m-2) • ddC q z) ∧
      (∀ z v v' w w',
        Real.exp (-(m : ℝ)*(3*q z+1)) *
          (star (powerCoordinate m z (factorMap m z (v ⊗ₜ[ℂ] w))) *
            powerCoordinate m z (factorMap m z (v' ⊗ₜ[ℂ] w'))).re =
        (complexPair ((factorMetric m).inner z) v v' *
          complexPair ((weightMetric 2 1).inner z) w w').re) ∧
      (∀ z (v : Z), v ≠ 0 → 0 < RA z ![v, complexJ 1 v])

/-- Genuine ramified/noninjective pullback; curvature degenerates at its critical point. -/
def PullbackModel : Prop :=
  ∃ R : DifferentialForm 𝓘(ℝ,Z) Z 2,
    CurvatureLaw pulledWeightMetric R ∧
    (∀ z, R z = (ddC q (squareMap z)).compContinuousLinearMap
      (fderiv ℝ squareMap z)) ∧
    (∀ z (v : Z), R z ![v,complexJ 1 v] = 8 * ‖z‖^2 * ‖v‖^2) ∧
    R 0 = 0 ∧ (∀ z, z ≠ 0 → ∀ v, v ≠ 0 → 0 < R z ![v,complexJ 1 v])

/-- Nonempty base of complex dimension zero, but a genuine nonzero line fibre. -/
def ZeroDimensionModel : Prop :=
  let h := flatLineMetric (E := Model 0) (M := Model 0)
  CurvatureLaw h (0 : DifferentialForm 𝓘(ℝ,Model 0) (Model 0) 2) ∧
    (∀ x : Model 0, h.inner x (2 : ℂ) 2 = 4)

/-- Empty base does not force the independent complex model dimension to zero. -/
def EmptyModel : Prop :=
  ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E],
    letI : ChartedSpace E PEmpty.{uM+1} := ChartedSpace.empty E PEmpty.{uM+1}
    let h := flatLineMetric (E := E) (M := PEmpty.{uM+1})
    CurvatureLaw h (0 : DifferentialForm 𝓘(ℝ,E) PEmpty.{uM+1} 2)

/-- The complete conjunction of all eight genuine model conclusions. -/
def ConsumerFamily : Prop := GaussianModel ∧ BinaryModel ∧ PowerModel ∧
  ScaleRootModel ∧ FactorModel ∧ PullbackModel ∧ ZeroDimensionModel ∧ EmptyModel.{uE,uM}
end HermitianLineCurvatureOriginal

namespace HermitianLineCurvatureNative
open HermitianCurvatureModels
universe uE uM
/-- Nonconstant Gaussian metric, nonzero curvature, and a varying exp(z) frame. -/
def GaussianModel : Prop :=
  ∃ R : DifferentialForm 𝓘(ℝ,Z) Z 2,
    CurvatureLaw (weightMetric 1 0) R ∧
    (∀ z, R z = ddC q z) ∧
    (∀ z v, R z ![v, complexJ 1 v] = 2 * ‖v‖^2) ∧
    (∀ z (v : Z), v ≠ 0 → 0 < R z ![v, complexJ 1 v]) ∧
    (∀ z, ddC (fun y => -Real.log ((weightMetric 1 0).inner y
      (Complex.exp (y 0)) (Complex.exp (y 0)))) z = R z)

/-- Different nonconstant weights give a genuine native binary tensor metric. -/
def BinaryModel : Prop :=
  letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  letI (x : Z) : TopologicalSpace (L x ⊗[ℂ] L x) :=
    Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ L L x
  letI : TopologicalSpace
      (TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x)) :=
    Bundle.TensorProduct.tensorTotalSpaceTop
      (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
  letI : FiberBundle (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x) :=
    Bundle.TensorProduct.fiberBundle
      (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
  letI : VectorBundle ℂ (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x) :=
    Bundle.TensorProduct.vectorBundle
      (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
  letI : ContMDiffVectorBundle ∞ (ℂ ⊗[ℂ] ℂ)
      (fun x : Z => L x ⊗[ℂ] L x) 𝓘(ℂ, Z) :=
    (Bundle.TensorProduct.vectorPrebundle
      (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ)
      (E₁ := L) (E₂ := L)).contMDiffVectorBundle 𝓘(ℂ, Z)
  ∃ realBundle : VectorBundle ℝ (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x),
  letI := realBundle
  ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Z) ∞
      (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x),
  ∃ R : DifferentialForm 𝓘(ℝ,Z) Z 2,
    CurvatureLaw g R ∧ Hermitian g ∧
    (∀ z v v' w w', complexPair (g.inner z) (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
      complexPair ((weightMetric 1 0).inner z) v v' *
        complexPair ((weightMetric 2 1).inner z) w w') ∧
    (∀ z, R z = (3 : ℝ) • ddC q z) ∧
    (∀ z, g.inner z ((1 : ℂ) ⊗ₜ[ℂ] 1) ((Complex.I : ℂ) ⊗ₜ[ℂ] Complex.I) =
      -Real.exp (-(3*q z+1)))

/-- All actual degrees and the fixed geometry-first metric system. -/
def PowerModel : Prop :=
  ∃ R : ℕ → DifferentialForm 𝓘(ℝ,Z) Z 2,
    (∀ m, let G := sharedPowerGeometry (E := Z) (V := L) m
      letI (x : Z) := G.fiberTop x
      letI := G.totalTop
      letI (x : Z) := G.addTop x
      letI (x : Z) := G.complexScalar x
      letI (x : Z) := G.realScalar x
      letI (x : Z) := G.t2 x
      letI := G.fiberBundle
      letI := G.complexBundle
      letI := G.realBundle
      letI := G.complexSmooth
      letI := G.realSmooth
      CurvatureLaw (canonicalPowerMetric m (weightMetric 1 0)
        (expWeightedLineMetric_hermitian _ _)) (R m)) ∧
    (∀ m z, R m z = (m : ℝ) • ddC q z) ∧ R 0 = 0 ∧
    (∀ m z v, R m z ![v,complexJ 1 v] = 2 * m * ‖v‖^2)

/-- Nonconstant scaling and prescribed positive roots with nonzero curvature. -/
def ScaleRootModel : Prop :=
  (∃ R S : DifferentialForm 𝓘(ℝ,Z) Z 2,
    CurvatureLaw (weightMetric 1 0) R ∧ CurvatureLaw (weightMetric (-1) 0) S ∧
    (∀ z v w, (weightMetric (-1) 0).inner z v w =
      Real.exp (2*q z) * (weightMetric 1 0).inner z v w) ∧
    (∀ z, S z = -ddC q z) ∧ S = -R) ∧
  (∀ m : ℕ, 0 < m →
    ∃ R : DifferentialForm 𝓘(ℝ,Z) Z 2,
      CurvatureLaw (weightMetric (1/(m : ℝ)) (1/(m : ℝ))) R ∧
      (∀ z (v w : Fin m → ℂ), complexPair ((weightMetric 1 1).inner z)
        (∏ i : Fin m, v i) (∏ i : Fin m, w i) =
        ∏ i : Fin m, complexPair ((weightMetric (1/(m : ℝ)) (1/(m : ℝ))).inner z)
          (v i) (w i)) ∧
      (∀ z, (m : ℝ) • R z = ddC q z))

/-- Both directions of the actual nonconstant factor total-space map are outputs. -/
def FactorMapSmooth : Prop :=
  ∀ m : ℕ, 0 < m →
    let G := sharedPowerGeometry (E := Z) (V := L) m
    letI (x : Z) := G.fiberTop x
    letI := G.totalTop
    letI (x : Z) := G.addTop x
    letI (x : Z) := G.complexScalar x
    letI (x : Z) := G.realScalar x
    letI (x : Z) := G.t2 x
    letI := G.fiberBundle
    letI := G.complexBundle
    letI := G.realBundle
    letI := G.complexSmooth
    letI := G.realSmooth
    letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
      DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
    letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
      DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
    letI (x : Z) : TopologicalSpace (L x ⊗[ℂ] L x) :=
      Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ L L x
    letI : TopologicalSpace
        (TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x)) :=
      Bundle.TensorProduct.tensorTotalSpaceTop
        (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
    letI : FiberBundle (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x) :=
      Bundle.TensorProduct.fiberBundle
        (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
    letI : VectorBundle ℂ (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x) :=
      Bundle.TensorProduct.vectorBundle
        (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
    letI : ContMDiffVectorBundle ∞ (ℂ ⊗[ℂ] ℂ)
        (fun x : Z => L x ⊗[ℂ] L x) 𝓘(ℂ, Z) :=
      (Bundle.TensorProduct.vectorPrebundle
        (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ)
        (E₁ := L) (E₂ := L)).contMDiffVectorBundle 𝓘(ℂ, Z)
    ∃ Φ : ∀ z, (L z ⊗[ℂ] L z) ≃L[ℂ] GlobalHermitianTensorPower.PowerFiber (V := L) m z,
      (∀ z, (Φ z).toLinearEquiv = factorMap m z) ∧
      ContMDiff ((𝓘(ℂ,Z)).prod 𝓘(ℂ,ℂ ⊗[ℂ] ℂ))
        ((𝓘(ℂ,Z)).prod 𝓘(ℂ,ℂ)) ∞
        (fun a : TotalSpace (ℂ ⊗[ℂ] ℂ) (fun z => L z ⊗[ℂ] L z) =>
          TotalSpace.mk' ℂ a.proj (Φ a.proj a.2)) ∧
      ContMDiff ((𝓘(ℂ,Z)).prod 𝓘(ℂ,ℂ))
        ((𝓘(ℂ,Z)).prod 𝓘(ℂ,ℂ ⊗[ℂ] ℂ)) ∞
        (fun a : TotalSpace ℂ (GlobalHermitianTensorPower.PowerFiber (V := L) m) =>
          TotalSpace.mk' (E := fun z => L z ⊗[ℂ] L z)
            (ℂ ⊗[ℂ] ℂ) a.proj ((Φ a.proj).symm a.2))

/-- Nonconstant exp(z) factor map, actual original pairings and quotient curvature.
The SOURCE proof plan transports the displayed algebraic map through the already
constructed native power/binary charts to prove both total-space smoothness laws. -/
def FactorModel : Prop :=
  FactorMapSmooth ∧
  ∀ m : ℕ, 0 < m →
    ∃ RA RF RH : DifferentialForm 𝓘(ℝ,Z) Z 2,
      CurvatureLaw (factorMetric m) RA ∧ CurvatureLaw (weightMetric 2 1) RF ∧
      CurvatureLaw (weightMetric 3 1) RH ∧ RA + RF = (m : ℝ) • RH ∧
      (∀ z, RA z = ((3 : ℝ)*m-2) • ddC q z) ∧
      (∀ z v v' w w',
        Real.exp (-(m : ℝ)*(3*q z+1)) *
          (star (powerCoordinate m z (factorMap m z (v ⊗ₜ[ℂ] w))) *
            powerCoordinate m z (factorMap m z (v' ⊗ₜ[ℂ] w'))).re =
        (complexPair ((factorMetric m).inner z) v v' *
          complexPair ((weightMetric 2 1).inner z) w w').re) ∧
      (∀ z (v : Z), v ≠ 0 → 0 < RA z ![v, complexJ 1 v])

/-- Genuine ramified/noninjective pullback; curvature degenerates at its critical point. -/
def PullbackModel : Prop :=
  ∃ R : DifferentialForm 𝓘(ℝ,Z) Z 2,
    CurvatureLaw pulledWeightMetric R ∧
    (∀ z, R z = (ddC q (squareMap z)).compContinuousLinearMap
      (fderiv ℝ squareMap z)) ∧
    (∀ z (v : Z), R z ![v,complexJ 1 v] = 8 * ‖z‖^2 * ‖v‖^2) ∧
    R 0 = 0 ∧ (∀ z, z ≠ 0 → ∀ v, v ≠ 0 → 0 < R z ![v,complexJ 1 v])

/-- Nonempty base of complex dimension zero, but a genuine nonzero line fibre. -/
def ZeroDimensionModel : Prop :=
  let h := flatLineMetric (E := Model 0) (M := Model 0)
  CurvatureLaw h (0 : DifferentialForm 𝓘(ℝ,Model 0) (Model 0) 2) ∧
    (∀ x : Model 0, h.inner x (2 : ℂ) 2 = 4)

/-- Empty base does not force the independent complex model dimension to zero. -/
def EmptyModel : Prop :=
  ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E],
    letI : ChartedSpace E PEmpty.{uM+1} := ChartedSpace.empty E PEmpty.{uM+1}
    let h := flatLineMetric (E := E) (M := PEmpty.{uM+1})
    CurvatureLaw h (0 : DifferentialForm 𝓘(ℝ,E) PEmpty.{uM+1} 2)

/-- The complete conjunction of all eight genuine model conclusions. -/
def ConsumerFamily : Prop := GaussianModel ∧ BinaryModel ∧ PowerModel ∧
  ScaleRootModel ∧ FactorModel ∧ PullbackModel ∧ ZeroDimensionModel ∧ EmptyModel.{uE,uM}
end HermitianLineCurvatureNative

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.QuotientCurvature
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.GenuineModels

/-! Native model identities used by the complete genuine curvature consumers. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry HermitianCurvatureModels
namespace HermitianCurvatureCandidates
universe uE uM

/-- The trivial line has its literal scalar coordinate at every base point. -/
theorem trivial_line_coordinate (y x : Z) :
    extendedLineCoordinate (trivializationAt ℂ L y) x = LinearEquiv.refl ℂ ℂ := by
  rw [extendedLineCoordinate_of_mem _ (show x ∈ (trivializationAt ℂ L y).baseSet from mem_univ x)]
  apply LinearEquiv.ext
  intro v
  rw [Trivialization.linearEquivAt_apply]
  rfl

section FactorModelGeometry
variable (m : ℕ)
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelPowerFiberTopology (z :
    Z) : TopologicalSpace (GlobalHermitianTensorPower.PowerFiber (V := L) m z) :=
  (sharedPowerGeometry (E := Z) (V := L) m).fiberTop z
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelPowerTotalTopology : TopologicalSpace
    (TotalSpace ℂ (GlobalHermitianTensorPower.PowerFiber (V := L) m)) :=
  (sharedPowerGeometry (E := Z) (V := L) m).totalTop
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelPowerAddTopology (z : Z) : IsTopologicalAddGroup
    (GlobalHermitianTensorPower.PowerFiber (V := L) m z) :=
  (sharedPowerGeometry (E := Z) (V := L) m).addTop z
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelPowerComplexScalar (z :
    Z) : ContinuousSMul ℂ (GlobalHermitianTensorPower.PowerFiber (V := L) m z) :=
  (sharedPowerGeometry (E := Z) (V := L) m).complexScalar z
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelPowerRealScalar (z : Z) : ContinuousConstSMul ℝ
    (GlobalHermitianTensorPower.PowerFiber (V := L) m z) :=
  (sharedPowerGeometry (E := Z) (V := L) m).realScalar z
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelPowerT2 (z :
    Z) : T2Space (GlobalHermitianTensorPower.PowerFiber (V := L) m z) :=
  (sharedPowerGeometry (E := Z) (V := L) m).t2 z
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelPowerFiberBundle :
    FiberBundle ℂ (GlobalHermitianTensorPower.PowerFiber (V := L) m) :=
  (sharedPowerGeometry (E := Z) (V := L) m).fiberBundle
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelPowerComplexBundle :
    VectorBundle ℂ ℂ (GlobalHermitianTensorPower.PowerFiber (V := L) m) :=
  (sharedPowerGeometry (E := Z) (V := L) m).complexBundle
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelPowerRealBundle :
    VectorBundle ℝ ℂ (GlobalHermitianTensorPower.PowerFiber (V := L) m) :=
  (sharedPowerGeometry (E := Z) (V := L) m).realBundle
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelPowerComplexSmooth : ContMDiffVectorBundle ∞ ℂ
    (GlobalHermitianTensorPower.PowerFiber (V := L) m) 𝓘(ℂ, Z) :=
  (sharedPowerGeometry (E := Z) (V := L) m).complexSmooth
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelFactorTensorNorm : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelFactorTensorSpace : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelFactorFiberTopology (x : Z) : TopologicalSpace (L x ⊗[ℂ] L x) :=
    Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ L L x
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelFactorTotalTopology : TopologicalSpace
      (TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x)) :=
    Bundle.TensorProduct.tensorTotalSpaceTop
      (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelFactorFiberBundle : FiberBundle (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x) :=
    Bundle.TensorProduct.fiberBundle
      (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelFactorComplexBundle : VectorBundle ℂ (ℂ ⊗[ℂ] ℂ) (fun x : Z => L x ⊗[ℂ] L x) :=
    Bundle.TensorProduct.vectorBundle
      (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ) (E₁ := L) (E₂ := L)
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance modelFactorComplexSmooth : ContMDiffVectorBundle ∞ (ℂ ⊗[ℂ] ℂ)
      (fun x : Z => L x ⊗[ℂ] L x) 𝓘(ℂ, Z) :=
    (Bundle.TensorProduct.vectorPrebundle
      (𝕜 := ℂ) (B := Z) (F₁ := ℂ) (F₂ := ℂ)
      (E₁ := L) (E₂ := L)).contMDiffVectorBundle 𝓘(ℂ, Z)

/-- The actual power coordinate is continuous in the original native geometry. -/
def modelPowerCLE (z : Z) : GlobalHermitianTensorPower.PowerFiber (V := L) m z ≃L[ℂ] ℂ :=
  coordinateContinuous m (extendedLineCoordinate (trivializationAt ℂ L z) z)

/-- The preferred coordinate is exactly the original constant-base-ring equivalence. -/
theorem modelPowerCLE_original (z : Z) :
    (modelPowerCLE m z).toLinearEquiv = powerCoordinate m z := by
  change coordinate m (extendedLineCoordinate (trivializationAt ℂ L z) z) = _
  rw [trivial_line_coordinate]
  apply LinearEquiv.toLinearMap_injective
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp [coordinate_tprod, powerCoordinate]

/-- The same power coordinate is the actual chart at every other base point. -/
theorem modelPowerCLE_chart (y z : Z) (v : GlobalHermitianTensorPower.PowerFiber (V := L) m z) :
    modelPowerCLE m z v =
      ((trivializationAt ℂ (GlobalHermitianTensorPower.PowerFiber (V := L) m) y)
        (TotalSpace.mk' ℂ z v)).2 := by
  change coordinate m (extendedLineCoordinate (trivializationAt ℂ L z) z) v =
    coordinate m (extendedLineCoordinate (trivializationAt ℂ L y) z) v
  rw [trivial_line_coordinate, trivial_line_coordinate]

/-- The binary coordinate is the original continuous tensor-product equivalence. -/
def modelBinaryCLE (z : Z) : (L z ⊗[ℂ] L z) ≃L[ℂ] ℂ :=
  binaryCoordinateContinuous z (LinearEquiv.refl ℂ ℂ) (LinearEquiv.refl ℂ ℂ)

/-- Actual binary chart identification. -/
theorem modelBinaryCLE_chart (y z : Z) (v : L z ⊗[ℂ] L z) :
    modelBinaryCLE z v = binaryModelCoordinate
      ((trivializationAt (ℂ ⊗[ℂ] ℂ) (fun x => L x ⊗[ℂ] L x) y)
        (TotalSpace.mk' (ℂ ⊗[ℂ] ℂ) z v)).2 := by
  have he := binary_trivialization_coordinate (V := L) (W := L) y z
    (show z ∈ (trivializationAt ℂ L y).baseSet ∩ (trivializationAt ℂ L y).baseSet from
      ⟨mem_univ z, mem_univ z⟩) v
  rw [trivial_line_coordinate] at he
  exact he

/-- The genuine exp(z) factor map, continuously upgraded on the fixed original fibres. -/
def modelFactorCLE (z : Z) : (L z ⊗[ℂ] L z) ≃L[ℂ]
    GlobalHermitianTensorPower.PowerFiber (V := L) m z :=
  (modelBinaryCLE z).trans ((ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ)
    (Units.mk0 (Complex.exp (z 0)) (Complex.exp_ne_zero _))).trans (modelPowerCLE m z).symm)

/-- This continuous map has the literal originally prescribed algebraic value. -/
theorem modelFactorCLE_original (z : Z) :
    (modelFactorCLE m z).toLinearEquiv = factorMap m z := by
  change ((modelBinaryCLE z).toLinearEquiv.trans
    ((ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ)
      (Units.mk0 (Complex.exp (z 0)) (Complex.exp_ne_zero _))).toLinearEquiv.trans
        (modelPowerCLE m z).toLinearEquiv.symm)) = _
  rw [modelPowerCLE_original]
  congr 1
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext
  ext
  simp [modelBinaryCLE, binaryCoordinateContinuous, binaryCoordinate_tmul]

/-- Forward holomorphic smoothness uses the literal native charts. -/
theorem modelFactorCLE_smooth :
    ContMDiff ((𝓘(ℂ, Z)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ)) ((𝓘(ℂ, Z)).prod 𝓘(ℂ, ℂ)) ∞
      (fun a : TotalSpace (ℂ ⊗[ℂ] ℂ) (fun z => L z ⊗[ℂ] L z) =>
        TotalSpace.mk' ℂ a.proj (modelFactorCLE m a.proj a.2)) := by
  intro a
  have hi := contMDiffAt_totalSpace.mp
    (show ContMDiffAt ((𝓘(ℂ, Z)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ))
      ((𝓘(ℂ, Z)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ)) ∞
      (id : TotalSpace (ℂ ⊗[ℂ] ℂ) (fun z => L z ⊗[ℂ] L z) → _) a from contMDiffAt_id)
  rw [contMDiffAt_totalSpace]
  refine ⟨hi.1, ?_⟩
  have hc := binaryModelCoordinate.toContinuousLinearMap.contMDiff.contMDiffAt.comp a hi.2
  have he : ContMDiff 𝓘(ℂ, Z) 𝓘(ℂ, ℂ) ∞ (fun z : Z => Complex.exp (z 0)) :=
    (Complex.contDiff_exp.comp (contDiff_piLp_apply 2)).contMDiff
  have hs := (he.contMDiffAt.comp a hi.1).mul hc
  refine hs.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  intro b
  change ((trivializationAt ℂ (GlobalHermitianTensorPower.PowerFiber (V := L) m) a.proj)
      (TotalSpace.mk' ℂ b.proj (modelFactorCLE m b.proj b.2))).2 =
    Complex.exp (b.proj 0) * binaryModelCoordinate
      ((trivializationAt (ℂ ⊗[ℂ] ℂ) (fun z => L z ⊗[ℂ] L z) a.proj) b).2
  rw [← modelPowerCLE_chart m a.proj, ← modelBinaryCLE_chart a.proj]
  change modelPowerCLE m b.proj ((modelPowerCLE m b.proj).symm _) =
    Complex.exp (b.proj 0) * modelBinaryCLE b.proj b.2
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Inverse smoothness uses exp(-z) and the same native chart inverses. -/
theorem modelFactorCLE_inverse_smooth :
    ContMDiff ((𝓘(ℂ, Z)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, Z)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ)) ∞
      (fun a : TotalSpace ℂ (GlobalHermitianTensorPower.PowerFiber (V := L) m) =>
        TotalSpace.mk' (E := fun z => L z ⊗[ℂ] L z)
          (ℂ ⊗[ℂ] ℂ) a.proj ((modelFactorCLE m a.proj).symm a.2)) := by
  intro a
  have hi := contMDiffAt_totalSpace.mp
    (show ContMDiffAt ((𝓘(ℂ, Z)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, Z)).prod 𝓘(ℂ, ℂ)) ∞
      (id : TotalSpace ℂ (GlobalHermitianTensorPower.PowerFiber (V := L) m) → _) a from
      contMDiffAt_id)
  rw [contMDiffAt_totalSpace]
  refine ⟨hi.1, ?_⟩
  have he : ContMDiff 𝓘(ℂ, Z) 𝓘(ℂ, ℂ) ∞ (fun z : Z => Complex.exp (-(z 0))) :=
    (Complex.contDiff_exp.comp ((contDiff_piLp_apply 2).neg)).contMDiff
  have hs := (he.contMDiffAt.comp a hi.1).mul hi.2
  refine (binaryModelCoordinate.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp a hs)
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  intro b
  apply binaryModelCoordinate.injective
  change binaryModelCoordinate
      ((trivializationAt (ℂ ⊗[ℂ] ℂ) (fun z => L z ⊗[ℂ] L z) a.proj)
        (TotalSpace.mk' (ℂ ⊗[ℂ] ℂ) b.proj ((modelFactorCLE m b.proj).symm b.2))).2 =
    binaryModelCoordinate (binaryModelCoordinate.symm
      (Complex.exp (-(b.proj 0)) *
        ((trivializationAt ℂ (GlobalHermitianTensorPower.PowerFiber (V := L) m) a.proj) b).2))
  rw [← modelBinaryCLE_chart a.proj, ← modelPowerCLE_chart m a.proj]
  change modelBinaryCLE b.proj ((modelBinaryCLE b.proj).symm
    ((Complex.exp (b.proj 0))⁻¹ * modelPowerCLE m b.proj b.2)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [ContinuousLinearEquiv.apply_symm_apply, Complex.exp_neg]
end FactorModelGeometry

/-- Both smooth directions of the genuine nonconstant model map are produced. -/
theorem factor_map_smooth : HermitianLineCurvatureOriginal.FactorMapSmooth := by
  intro m _hm
  dsimp only
  exact ⟨modelFactorCLE m, modelFactorCLE_original m,
    modelFactorCLE_smooth m, modelFactorCLE_inverse_smooth m⟩
end HermitianCurvatureCandidates

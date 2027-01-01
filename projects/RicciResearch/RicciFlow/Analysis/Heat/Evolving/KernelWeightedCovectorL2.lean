/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeWeightedPairing
import RicciFlow.Analysis.Sobolev.CovariantL2Pairing

/-! The actual weighted covector energy represented in the geometric L²
completion by multiplication by sqrt(K). Smooth data have dense image. -/

noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)

/-- The canonical realization of smooth covectors with their heat-weighted
energy in the actual unweighted geometric L² completion. -/
def kernelWeightedCovectorToL2 (x : M) :
    Tensor0SField (I := I) (M := M) ∞ 1 →ₗ[ℝ] TensorL2 0 1 (g s) :=
  SmoothCcTensor.toL2.toLinearMap.comp
    ((smoothTensorScalarMul (g s) 0 1 (kernelSqrtDensity hK has hst htb x)).comp
      (compactTensorToCovariantEquiv (g s) 1).symm.toLinearMap)

/-- The weighted realization is exactly multiplication by sqrt(K), followed
by the canonical inclusion of actual smooth compact tensors into L². -/
theorem kernelWeightedCovectorToL2_apply (x : M)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    kernelWeightedCovectorToL2 hK has hst htb x η =
      SmoothCcTensor.toL2 (smoothTensorScalarMul (g s) 0 1
        (kernelSqrtDensity hK has hst htb x) (compactCovariantTensor (g s) η)) := rfl

/-- Its squared norm is the exact earlier covector energy for the conjugate heat measure. -/
theorem kernelWeightedCovectorToL2_norm_sq (x : M)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ‖kernelWeightedCovectorToL2 hK has hst htb x η‖ ^ 2 =
      ∫ y, normSq0S (g s) y 1 (η y) ∂conjugateKernelMeasure g K t x s := by
  rw [kernelWeightedCovectorToL2_apply, kernelSqrtData_norm_sq,
    compactTensorToCovariant_compactCovariantTensor]

/-- The weighted realization preserves the exact covector pairing for
the conjugate heat measure. -/
theorem kernelWeightedCovectorToL2_inner (x : M)
    (η ζ : Tensor0SField (I := I) (M := M) ∞ 1) :
    ⟪kernelWeightedCovectorToL2 hK has hst htb x η,
      kernelWeightedCovectorToL2 hK has hst htb x ζ⟫_ℝ =
        ∫ y, inner0S (g s) y 1 (η y) (ζ y) ∂conjugateKernelMeasure g K t x s := by
  rw [kernelWeightedCovectorToL2_apply, kernelWeightedCovectorToL2_apply,
    inner_toL2_eq_integral_inner0S, ← hK.kernelEvolution_eq_integral has hst.le htb]
  simp only [kernelEvolution, hst.ne', ↓reduceIte]
  apply integral_congr_ae
  filter_upwards [] with y
  have hη : compactTensorToCovariant (g s) (smoothTensorScalarMul (g s) 0 1
      (kernelSqrtDensity hK has hst htb x) (compactCovariantTensor (g s) η)) y =
        kernelSqrtDensity hK has hst htb x y • η y := by
    change kernelSqrtDensity hK has hst htb x y •
      compactTensorToCovariant (g s) (compactCovariantTensor (g s) η) y = _
    rw [compactTensorToCovariant_compactCovariantTensor]
  have hζ : compactTensorToCovariant (g s) (smoothTensorScalarMul (g s) 0 1
      (kernelSqrtDensity hK has hst htb x) (compactCovariantTensor (g s) ζ)) y =
        kernelSqrtDensity hK has hst htb x y • ζ y := by
    change kernelSqrtDensity hK has hst htb x y •
      compactTensorToCovariant (g s) (compactCovariantTensor (g s) ζ) y = _
    rw [compactTensorToCovariant_compactCovariantTensor]
  rw [hη, hζ, inner0S_smul_left, inner0S_smul_right, ← mul_assoc, ← pow_two,
    kernelSqrtDensity_sq]

/-- Every ordinary smooth core tensor occurs in the weighted realization;
the reciprocal square root gives an actual smooth preimage. -/
theorem kernelWeightedCovectorToL2_invSqrt (x : M) (T : SmoothCcTensor (g s) 0 1) :
    kernelWeightedCovectorToL2 hK has hst htb x
      (compactTensorToCovariant (g s) (smoothTensorScalarMul (g s) 0 1
        (kernelInvSqrtDensity hK has hst htb x) T)) = SmoothCcTensor.toL2 T := by
  rw [kernelWeightedCovectorToL2_apply, compactCovariantTensor_compactTensorToCovariant,
    ← tensorL2ScalarMul_toL2, ← tensorL2ScalarMul_toL2]
  exact tensorL2ScalarMul_inverse (g s) 0 1 _ _ (kernelSqrtDensity_mul_inv hK has hst htb x) _

/-- Strict positivity of the heat density makes the weighted inclusion
injective on actual smooth covector fields, not only modulo null sets. -/
theorem kernelWeightedCovectorToL2_injective (x : M) :
    Function.Injective (kernelWeightedCovectorToL2 hK has hst htb x) := by
  intro η ζ h
  have hinv (y : M) : kernelInvSqrtDensity hK has hst htb x y *
      kernelSqrtDensity hK has hst htb x y = 1 :=
    (mul_comm _ _).trans (kernelSqrtDensity_mul_inv hK has hst htb x y)
  simp only [kernelWeightedCovectorToL2_apply, ← tensorL2ScalarMul_toL2] at h
  have he := congrArg (tensorL2ScalarMul (g s) 0 1
    (kernelInvSqrtDensity hK has hst htb x)) h
  simp only [tensorL2ScalarMul_inverse (g s) 0 1 _ _ hinv] at he
  have hc := SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq _ _ he
  have hf := congrArg (compactTensorToCovariant (g s)) hc
  simpa only [compactTensorToCovariant_compactCovariantTensor] using hf

/-- Smooth covectors are dense in the normalized geometric L² realization. -/
theorem kernelWeightedCovectorToL2_denseRange (x : M) :
    DenseRange (kernelWeightedCovectorToL2 hK has hst htb x) := by
  apply Dense.mono _ (SmoothCcTensor.denseRange_toL2 (g := g s) (r := 0) (s := 1))
  rintro _ ⟨T, rfl⟩
  exact ⟨_, kernelWeightedCovectorToL2_invSqrt hK has hst htb x T⟩

end RicciFlow.Analysis.Heat.Evolving

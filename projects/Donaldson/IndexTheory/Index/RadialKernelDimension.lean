import IndexTheory.Index.RegularFiberLinear
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RadialKernelDimension
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A split combined derivative supplies surjectivity of the scalar radial
restriction on the literal phase kernel. No additional regularity is assumed. -/
theorem restriction_surjective (A : X →L[ℝ] F) (b : X →L[ℝ] ℝ)
    (T : F × ℝ →L[ℝ] X) (hT : (A.prod b).comp T=ContinuousLinearMap.id ℝ _) :
    Function.Surjective (b.comp A.ker.subtypeL) := by
  intro t
  have ht := congrArg (fun L : F × ℝ →L[ℝ] F × ℝ => L (0,t)) hT
  refine ⟨⟨T (0,t),congrArg Prod.fst ht⟩,congrArg Prod.snd ht⟩

/-- The actual triple kernel inherits finite dimension from the actual phase
kernel, by the norm-preserving combined-kernel identification. -/
theorem finite_combined_kernel (A : X →L[ℝ] F) (b : X →L[ℝ] ℝ)
    [FiniteDimensional ℝ A.ker] : FiniteDimensional ℝ (A.prod b).ker := by
  let e := RegularFiberLinear.combinedKernelEquiv A b
  exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective

/-- The scalar radial equation cuts the finite phase kernel by exactly one
real dimension. Both kernels carry their original inherited norms. -/
theorem finrank_combined_add_one (A : X →L[ℝ] F) (b : X →L[ℝ] ℝ)
    [FiniteDimensional ℝ A.ker] (hs : Function.Surjective (b.comp A.ker.subtypeL)) :
    Module.finrank ℝ (A.prod b).ker + 1=Module.finrank ℝ A.ker := by
  have hn : (b.comp A.ker.subtypeL).toLinearMap ≠ 0 := by
    intro hz
    obtain ⟨v,hv⟩ := hs 1
    have hv0 := congrArg (fun L : A.ker →ₗ[ℝ] ℝ => L v) hz
    have : (1:ℝ)=0 := hv.symm.trans hv0
    exact one_ne_zero this
  rw [(RegularFiberLinear.combinedKernelEquiv A b).toLinearEquiv.finrank_eq]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hn

/-- The phase index identity gives the boundary dimension, with no numerical
Atiyah--Singer formula and no independently supplied boundary dimension. -/
theorem finrank_combined_of_index (A : X →L[ℝ] F) (b : X →L[ℝ] ℝ)
    [FiniteDimensional ℝ A.ker] (hs : Function.Surjective (b.comp A.ker.subtypeL))
    (k : ℤ) (hk : (Module.finrank ℝ A.ker : ℤ)=2*k-1) :
    (Module.finrank ℝ (A.prod b).ker : ℤ)=2*k-2 := by
  have h := finrank_combined_add_one A b hs
  have hz : (Module.finrank ℝ (A.prod b).ker : ℤ)+1=(Module.finrank ℝ A.ker : ℤ) :=
    by exact_mod_cast h
  omega

/-- The genuine full right inverse and phase index identity yield all finite
boundary-model data. Radial surjectivity is derived from that same right inverse. -/
theorem combined_model_data (A : X →L[ℝ] F) (b : X →L[ℝ] ℝ)
    [FiniteDimensional ℝ A.ker] (T : F × ℝ →L[ℝ] X)
    (hT : (A.prod b).comp T=ContinuousLinearMap.id ℝ _)
    (k : ℤ) (hk : (Module.finrank ℝ A.ker : ℤ)=2*k-1) :
    FiniteDimensional ℝ (A.prod b).ker ∧
      (Module.finrank ℝ (A.prod b).ker : ℤ)=2*k-2 ∧ 1≤k := by
  have hd := finrank_combined_of_index A b (restriction_surjective A b T hT) k hk
  refine ⟨finite_combined_kernel A b,hd,?_⟩
  have hnonneg : (0:ℤ)≤(Module.finrank ℝ (A.prod b).ker : ℤ) := Int.natCast_nonneg _
  omega

end IndexTheory.Index.RadialKernelDimension
#lint- only unusedArguments simpNF synTaut

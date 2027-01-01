import IndexTheory.Index.RegularFredholmKernelOrientation
import IndexTheory.Index.KernelCancellationNaturality
import Mathlib.Tactic.Linter

/-! Equivariance of cancellation on literal operator kernels. Actual
intertwining maps construct both kernel transports and the commuting
stabilization square. Equivariance of a chosen right inverse is not assumed. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.Index.RegularKernelOrientationTransport

open StabilizedKernelOrientationCancellation RegularFredholmKernelOrientation

variable {E E' F F' W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup W] [NormedSpace ℝ W]

section Kernels
variable (A : E →L[ℝ] F) (A' : E' →L[ℝ] F')
  (T : E ≃L[ℝ] E') (U : F ≃L[ℝ] F')
  (hA : ∀ x, A' (T x) = U (A x))

include hA in
theorem map_kernel : A.ker.map T.toLinearEquiv.toLinearMap = A'.ker := by
  ext x'
  constructor
  · rintro ⟨x, hx, rfl⟩
    change A' (T x) = 0
    rw [hA, show A x = 0 from hx, map_zero]
  · intro hx
    refine ⟨T.symm x', ?_, T.apply_symm_apply x'⟩
    change A (T.symm x') = 0
    apply U.injective
    rw [map_zero, ← hA, T.apply_symm_apply]
    exact hx

def kernelEquiv : A.ker ≃L[ℝ] A'.ker :=
  T.ofSubmodules A.ker A'.ker (map_kernel A A' T U hA)

theorem kernelEquiv_apply (k : A.ker) : (kernelEquiv A A' T U hA k).val = T k.val := rfl

end Kernels

variable (A : E →L[ℝ] F) (A' : E' →L[ℝ] F')
  (T : E ≃L[ℝ] E') (U : F ≃L[ℝ] F')
  (hA : ∀ x, A' (T x) = U (A x))
  (J : W →L[ℝ] F) (J' : W →L[ℝ] F')
  (hJ : ∀ w, J' w = U (J w))

include hA hJ in
theorem augmented_intertwines (v : E × W) :
    (A'.coprod J') ((T.prodCongr (ContinuousLinearEquiv.refl ℝ W)) v) =
      U ((A.coprod J) v) := by
  change A' (T v.1) + J' v.2 = U (A v.1 + J v.2)
  rw [hA, hJ, map_add]

def augmentedKernelEquiv : (A.coprod J).ker ≃L[ℝ] (A'.coprod J').ker :=
  kernelEquiv (A.coprod J) (A'.coprod J')
    (T.prodCongr (ContinuousLinearEquiv.refl ℝ W)) U
    (augmented_intertwines A A' T U hA J J' hJ)

omit A A' hA J J' hJ in
def transportedRightInverse (R : F →L[ℝ] E) : F' →L[ℝ] E' :=
  T.toContinuousLinearMap.comp (R.comp U.symm.toContinuousLinearMap)

omit J J' hJ in
include hA in
theorem transportedRightInverse_spec (R : F →L[ℝ] E)
    (hR : A.comp R = ContinuousLinearMap.id ℝ F) :
    A'.comp (transportedRightInverse T U R) = ContinuousLinearMap.id ℝ F' := by
  ext y
  change A' (T (R (U.symm y))) = y
  rw [hA, StabilizationTransition.apply_rightInverse A R hR, U.apply_symm_apply]

theorem split_square (R : F →L[ℝ] E)
    (hR : A.comp R = ContinuousLinearMap.id ℝ F) :
    ((LinearEquiv.refl ℝ W).prodCongr (kernelEquiv A A' T U hA).toLinearEquiv).trans
        (split A' (transportedRightInverse T U R)
          (transportedRightInverse_spec A A' T U hA R hR) J').toLinearEquiv =
      (split A R hR J).toLinearEquiv.trans
        (augmentedKernelEquiv A A' T U hA J J' hJ).toLinearEquiv := by
  apply LinearEquiv.ext
  intro v
  apply Subtype.ext
  change (T v.2.val - T (R (U.symm (J' v.1))), v.1) =
    (T (v.2.val - R (J v.1)), v.1)
  rw [hJ, U.symm_apply_apply, map_sub]

/-- Intertwining actual operators and preserving the augmented orientation
suffices to preserve the constructed regular-kernel orientation. Both
right-inverse choices are discharged internally. -/
theorem cancelledOrientation_transport
    (hFred : A.IsFredholm) (hreg : Function.Surjective A)
    (hFred' : A'.IsFredholm) (hreg' : Function.Surjective A')
    {ιW ιK ιS : Type*} [Fintype ιW]
    [Fintype ιK] [DecidableEq ιK] [Fintype ιS] [DecidableEq ιS]
    (bW : Module.Basis ιW ℝ W)
    (bK : Module.Basis ιK ℝ A.ker) (bK' : Module.Basis ιK ℝ A'.ker)
    (σ : ιW ⊕ ιK ≃ ιS)
    (o : Orientation ℝ (A.coprod J).ker ιS)
    (o' : Orientation ℝ (A'.coprod J').ker ιS)
    (ho : Orientation.map ιS (augmentedKernelEquiv A A' T U hA J J' hJ).toLinearEquiv o = o') :
    Orientation.map ιK (kernelEquiv A A' T U hA).toLinearEquiv
        (cancelledOrientation A hFred hreg J bW bK σ o) =
      cancelledOrientation A' hFred' hreg' J' bW bK' σ o' := by
  let R := rightInverse A hFred
  have hR := comp_rightInverse A hFred hreg
  rw [cancelledOrientation_eq A' hFred' hreg' J' bW bK' σ
    (transportedRightInverse T U R) (transportedRightInverse_spec A A' T U hA R hR)]
  exact KernelCancellationNaturality.inducedOrientation_naturality bW bK bK' σ
    (split A R hR J).toLinearEquiv
    (split A' (transportedRightInverse T U R)
      (transportedRightInverse_spec A A' T U hA R hR) J').toLinearEquiv
    (kernelEquiv A A' T U hA).toLinearEquiv
    (augmentedKernelEquiv A A' T U hA J J' hJ).toLinearEquiv
    (split_square A A' T U hA J J' hJ R hR) o o' ho

end IndexTheory.Index.RegularKernelOrientationTransport

#lint- only unusedArguments simpNF checkType synTaut

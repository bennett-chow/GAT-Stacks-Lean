import IndexTheory.Index.StabilizationTransition
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-! Changing an actual right inverse changes the stabilization splitting by
an explicit determinant-one shear. This is a compatibility lemma for the
eventual determinant construction, not a global orientation theorem. -/
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.StabilizationChoice

section Shear
variable {𝕜 K V : Type*} [Field 𝕜]
  [AddCommGroup K] [Module 𝕜 K] [AddCommGroup V] [Module 𝕜 V]

def shear (L : V →ₗ[𝕜] K) : K × V →ₗ[𝕜] K × V :=
  ((LinearMap.fst 𝕜 K V) + L.comp (LinearMap.snd 𝕜 K V)).prod (LinearMap.snd 𝕜 K V)

theorem shear_apply (L : V →ₗ[𝕜] K) (kv : K × V) :
    shear L kv = (kv.1 + L kv.2,kv.2) := rfl

/-- The zero-dimensional cases are included; no positivity of either rank
is used in the block determinant identity. -/
theorem det_shear [FiniteDimensional 𝕜 K] [FiniteDimensional 𝕜 V]
    (L : V →ₗ[𝕜] K) : (shear L).det = 1 := by
  classical
  let b := Module.finBasis 𝕜 K
  let c := Module.finBasis 𝕜 V
  rw [← LinearMap.det_toMatrix (b.prod c)]
  have hm : LinearMap.toMatrix (b.prod c) (b.prod c) (shear L) =
      Matrix.fromBlocks 1 (LinearMap.toMatrix c b L) 0 1 := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix,shear,Matrix.one_apply,Finsupp.single_apply,eq_comm]
  rw [hm,Matrix.det_fromBlocks_zero₂₁]
  simp
end Shear

section ActualKernels
variable {𝕜 E F V : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
variable (A : E →L[𝕜] F) (R S : F →L[𝕜] E)
  (hR : A.comp R = ContinuousLinearMap.id 𝕜 F)
  (hS : A.comp S = ContinuousLinearMap.id 𝕜 F) (J : V →L[𝕜] F)

def differenceIntoKernel : V →L[𝕜] A.ker :=
  ((S-R).comp J).codRestrict A.ker (by
    intro v
    change A (S (J v) - R (J v)) = 0
    rw [map_sub,StabilizationTransition.apply_rightInverse A S hS,
      StabilizationTransition.apply_rightInverse A R hR,sub_self])

/-- Compare the two actual stabilization splittings on the literal
old-kernel times the added parameter, with its original product topology. -/
def changeEquiv : (A.ker × V) ≃L[𝕜] (A.ker × V) :=
  (StabilizationTransition.kernelEquiv A R hR J).symm.trans
    (StabilizationTransition.kernelEquiv A S hS J)

theorem changeEquiv_eq_shear :
    (changeEquiv A R S hR hS J).toLinearEquiv.toLinearMap =
      shear (differenceIntoKernel A R S hR hS J).toLinearMap := by
  apply LinearMap.ext
  intro kv
  apply Prod.ext
  · apply Subtype.ext
    change kv.1.val - R (J kv.2) + S (J kv.2) =
      kv.1.val + (S (J kv.2) - R (J kv.2))
    abel
  · rfl

/-- Auxiliary right-inverse choices contribute determinant +1, including
zero-dimensional kernels and stabilizers, on the actual finite kernel. -/
theorem det_changeEquiv [FiniteDimensional 𝕜 A.ker] [FiniteDimensional 𝕜 V] :
    (changeEquiv A R S hR hS J).toLinearEquiv.toLinearMap.det = 1 := by
  rw [changeEquiv_eq_shear]
  exact det_shear _

theorem changeEquiv_cocycle (T : F →L[𝕜] E)
    (hT : A.comp T = ContinuousLinearMap.id 𝕜 F) :
    (changeEquiv A R S hR hS J).trans (changeEquiv A S T hS hT J) =
      changeEquiv A R T hR hT J := by
  ext kv <;> simp [changeEquiv]
end ActualKernels
end IndexTheory.Index.StabilizationChoice
#lint- only unusedArguments simpNF synTaut

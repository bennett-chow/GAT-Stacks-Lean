import Continuation.KirbySiebenmannE8CyclePairing.Basis
import Continuation.KirbySiebenmannE8PlumbingHomology.SimplyConnected
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! The actual absolute integral core Thom images are a basis of the full cohomology group. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson
namespace Smoothability.EightPlumbing
open Kummer TauCeti

private abbrev H := integralSingularCohomology 2 Plumbing
local instance : SimplyConnectedSpace Plumbing := simplyConnectedSpace_plumbing

/-- Coordinates of a cohomology class by evaluation on the genuine geometric core cycles. -/
def nativePeriods : H ≃ₗ[ℤ] (Fin 8 → ℤ) :=
  integralEvaluationTwoEquiv.trans (coreCycleBasis.constr ℤ).symm

theorem nativePeriods_apply (a : H) (j : Fin 8) :
    nativePeriods a j = capEvaluation 2 a (coreCycleBasis j) := rfl

/-- The linear combination of original core Thom images on absolute integral cochains. -/
def coreClassAssembly : (Fin 8 → ℤ) →ₗ[ℤ] H :=
  intLinearMapOfAdd {
    toFun := fun c => ∑ i, c i • integralCoreClass i
    map_zero' := by simp
    map_add' := by
      intro x y
      change (∑ i, (x i + y i) • integralCoreClass i) = _
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => add_zsmul (integralCoreClass i) (x i) (y i)) }

private theorem periodAssembly (c : Fin 8 → ℤ) : nativePeriods (coreClassAssembly c) =
    e8Plumbing.intersectionMatrix.transpose.mulVec c := by
  funext j
  let L := (capEvaluationLinearMap (X := Plumbing) 2).flip (coreCycleBasis j)
  change L (∑ i, c i • integralCoreClass i) = ∑ i, e8Plumbing.intersectionMatrix i j * c i
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, show L (integralCoreClass i) = _ from coreCycleBasis_pairing i j, zsmul_eq_mul]
  exact mul_comm _ _

theorem coreClassAssembly_bijective : Function.Bijective coreClassAssembly := by
  let A := e8Plumbing.intersectionMatrix.transpose
  have hdet : IsUnit A.det := by rw [Matrix.det_transpose, intersectionMatrix_det]; exact isUnit_one
  let h := (A.isUnit_iff_isUnit_det.mpr hdet).invertible
  let e := A.toLinearEquiv' h
  have he : (nativePeriods : H → _) ∘ (coreClassAssembly : _ → H) = e := by
    funext c
    exact (periodAssembly c).trans (Matrix.toLin'_apply A c).symm
  exact (Function.Bijective.of_comp_iff' nativePeriods.bijective _).mp (he.symm ▸ e.bijective)

/-- A basis on the original cochain cohomology carrier whose i-th vector is the genuine
image of the i-th core Thom class, using the unimodularity of their actual period matrix. -/
def coreCohomologyBasis : Module.Basis (Fin 8) ℤ H :=
  (Pi.basisFun ℤ (Fin 8)).map
    (LinearEquiv.ofBijective coreClassAssembly coreClassAssembly_bijective)

theorem coreCohomologyBasis_apply (i : Fin 8) : coreCohomologyBasis i = integralCoreClass i := by
  change (∑ j, (Pi.basisFun ℤ (Fin 8) i) j • integralCoreClass j) = integralCoreClass i
  simp [Pi.basisFun_apply, Pi.single_apply]

end Smoothability.EightPlumbing

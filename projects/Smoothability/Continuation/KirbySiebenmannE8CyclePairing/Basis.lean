import Continuation.KirbySiebenmannE8CyclePairing.Pairing
import Continuation.KirbySiebenmannE8PlumbingHomology.Sum

/-! A genuine integral basis of H₂ of the plumbed space given by the eight oriented core cycles. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson
namespace Smoothability.EightPlumbing
open Kummer TauCeti

/-- The integral linear combination of the actual embedded oriented geometric core cycles. -/
def cycleAssembly : (Fin 8 → ℤ) →ₗ[ℤ] integralSingularHomology 2 Plumbing :=
  intLinearMapOfAdd {
    toFun := fun c => ∑ i, c i • coreCycle i
    map_zero' := by simp
    map_add' := by
      intro x y
      change (∑ i, (x i + y i) • coreCycle i) = _
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => add_zsmul (coreCycle i) (x i) (y i)) }

private theorem corePeriod_symm_smul (n : ℤ) : corePeriod.symm n = n • positiveCoreFundamental := by
  apply corePeriod.injective
  rw [LinearEquiv.apply_symm_apply, map_zsmul,
    show corePeriod positiveCoreFundamental = 1 from corePeriod.apply_symm_apply 1, zsmul_eq_mul]
  simp

theorem cycleAssembly_bijective : Function.Bijective cycleAssembly := by
  let e : (Fin 8 → ℤ) ≃ (Fin 8 → integralSingularHomology 2 ProjectiveLine) :=
    Equiv.piCongrRight (fun _ => corePeriod.symm.toEquiv)
  let f (c : Fin 8 → integralSingularHomology 2 ProjectiveLine) :=
    ∑ i, integralSingularHomologyMap 2 (core i) (c i)
  have he : (cycleAssembly : _ → _) = f ∘ e := by
    funext c
    change (∑ i, c i • coreCycle i) =
      ∑ i, integralSingularHomologyMap 2 (core i) (corePeriod.symm (c i))
    apply Finset.sum_congr rfl
    intro i _
    rw [corePeriod_symm_smul, map_zsmul]
    rfl
  rw [he]
  exact core_homology_sum_bijective.comp e.bijective

/-- The normalized compact core cycles form an integral basis of the entire compact plumbing. -/
def coreCycleBasis : Module.Basis (Fin 8) ℤ (integralSingularHomology 2 Plumbing) :=
  (Pi.basisFun ℤ (Fin 8)).map (LinearEquiv.ofBijective cycleAssembly cycleAssembly_bijective)

theorem coreCycleBasis_apply (i : Fin 8) : coreCycleBasis i = coreCycle i := by
  change (∑ j, (Pi.basisFun ℤ (Fin 8) i) j • coreCycle j) = coreCycle i
  simp [Pi.basisFun_apply, Pi.single_apply]

theorem integralHomologyTwo_finrank :
    Module.finrank ℤ (integralSingularHomology 2 Plumbing) = 8 := by
  rw [Module.finrank_eq_card_basis coreCycleBasis]
  simp

theorem coreCycleBasis_pairing (i j : Fin 8) :
    capEvaluation 2 (integralCoreClass i) (coreCycleBasis j) =
      e8Plumbing.intersectionMatrix i j := by
  rw [coreCycleBasis_apply, capEvaluation_integralCoreClass_coreCycle]

end Smoothability.EightPlumbing

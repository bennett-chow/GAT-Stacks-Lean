import Continuation.KirbySiebenmannE8BoundaryHomology.Transverse
import Smoothability.Topology.RelativeWinding

/-! Positive unit winding in the actual cohomology group of the closed cocore disk and circle. -/
noncomputable section
open Set Topology CategoryTheory Metric
namespace Smoothability.EightPlumbing
open Kummer TauCeti

local instance : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ

/-- The physical circle of the actual cocore disk, oriented by its original complex coordinate. -/
def cocoreCircle : cocoreDomain.snd ≃ₜ Circle where
  toFun s := ⟨s.val.val, mem_sphere_zero_iff_norm.mpr s.property⟩
  invFun z := ⟨⟨z.val, mem_closedBall_zero_iff.mpr z.norm_coe.le⟩, z.norm_coe⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem disk_winding_map :
    puncturedComplexCircleHomotopyEquiv.toFun.comp (TopPair.Hom.snd cocorePlanePair).hom =
      ContinuousMap.ofClass cocoreCircle := by
  apply ContinuousMap.ext
  intro s
  apply Subtype.ext
  let z : ({0}ᶜ : Set ℂ) := (TopPair.Hom.snd cocorePlanePair) s
  have hz : z.val = s.val.val := cocorePlanePair_snd s
  calc
    _ = ‖z.val‖⁻¹ • z.val := puncturedComplexCircleHomotopyEquiv_apply z
    _ = s.val.val := by rw [hz, show ‖s.val.val‖ = 1 from s.property, inv_one, one_smul]
    _ = _ := rfl

private def connection : singularModuleCohomology ℤ 1 cocoreDomain.snd ≃ₗ[ℤ]
    cocoreDomain.singularCohomology Rℤ ℤ Rℤ 2 := by
  let : ContractibleSpace UnitDisk :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.mpr zero_le_one)
  let : IsIso (cocoreDomain.singularCohomologyδ Rℤ ℤ Rℤ 1 2 rfl) :=
    (cocoreDomain.shortExact_singularCochainComplexShortComplex Rℤ ℤ Rℤ).isIso_δ 1 2
      (by simp) (isZero_singularModuleCohomology_contractible ℤ 1 (X := UnitDisk) (by decide))
      (isZero_singularModuleCohomology_contractible ℤ 2 (X := UnitDisk) (by decide))
  exact (asIso (cocoreDomain.singularCohomologyδ Rℤ ℤ Rℤ 1 2 rfl)).toLinearEquiv

/-- Normalize the true integral relative two-cohomology by the original connecting
equivalence and positive circle winding. -/
def cocoreDiskPeriod : cocoreDomain.singularCohomology Rℤ ℤ Rℤ 2 ≃ₗ[ℤ] ℤ :=
  connection.symm.trans ((singularModuleCohomologyHomotopyEquiv ℤ 1
    cocoreCircle.toHomotopyEquiv).symm.trans circleFirstCohomologyEquiv)

theorem cocoreDiskPeriod_orientation : cocoreDiskPeriod cocoreDiskOrientation = 1 := by
  rw [cocoreDiskOrientation, complexLocalThomClass_pullback, disk_winding_map]
  let e := singularModuleCohomologyHomotopyEquiv ℤ 1 cocoreCircle.toHomotopyEquiv
  change circleFirstCohomologyEquiv (e.symm (connection.symm
    (connection (e circleWindingCohomologyClass)))) = 1
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    circleFirstCohomologyEquiv_winding]

theorem cocorePair_own_period (i : Fin 8) :
    cocoreDiskPeriod (TopPair.singularCohomologyMap (cocorePair i) 2 (relativeCoreClass i)) = 1 :=
  (congrArg cocoreDiskPeriod (cocorePair_own_class i)).trans cocoreDiskPeriod_orientation

end Smoothability.EightPlumbing

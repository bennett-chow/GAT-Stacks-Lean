import Continuation.KirbySiebenmannE8BoundaryHomology.Cocores
import Continuation.KirbySiebenmannE8Intersection.LocalIndex
import Smoothability.Topology.OpenEmbeddingExcision

/-! The actual cocore normal-disk pullback at infinity has its positive complex orientation. -/
noncomputable section
open CategoryTheory Set Topology Metric
namespace Smoothability.EightPlumbing
open Kummer TauCeti

local instance : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ
local notation "Pℂ" => TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)

private abbrev punctDisk := TopPair.ofSubset (X := TopCat.of UnitDisk) {s | (s : ℂ) ≠ 0}
private def openInUnit : C(OpenDisk, UnitDisk) :=
  ⟨inclusion ball_subset_closedBall, continuous_inclusion _⟩
private def openToUnit : transverseSource ⟶ punctDisk :=
  TopPair.ofSubsetMap (TopCat.ofHom openInUnit) fun _ h => h

private instance : IsIso (TopPair.singularCohomologyMap (R := Rℤ) (k := ℤ) (M := Rℤ)
    openToUnit 2) := by
  have hf : IsOpenEmbedding openInUnit := IsOpenEmbedding.inclusion (t := closedBall (0 : ℂ) 1)
    ball_subset_closedBall (isOpen_ball.preimage continuous_subtype_val)
  apply isIso_singularCohomologyMap_openEmbedding_ofSubset Rℤ Rℤ (TopCat.ofHom openInUnit)
    hf (fun _ => Iff.rfl) (isOpen_ne_fun continuous_subtype_val continuous_const)
  apply eq_univ_of_forall
  intro s
  by_cases hs : (s : ℂ) = 0
  · exact Or.inl ⟨⟨s.val, hs.symm ▸ mem_ball_self zero_lt_one⟩, rfl⟩
  · exact Or.inr hs

private def punctToPlane : punctDisk ⟶ Pℂ :=
  TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal _)) fun _ h => h

private def circleToPunct : cocoreDomain ⟶ punctDisk :=
  TopPair.ofSubsetMap (𝟙 _) fun s hs he => by
    change ‖(s : ℂ)‖ = 1 at hs
    change (s : ℂ) = 0 at he
    simp [he] at hs

/-- Include the actual unit disk and its boundary circle in the local complex pair at zero. -/
def cocorePlanePair : cocoreDomain ⟶ Pℂ := circleToPunct ≫ punctToPlane

theorem cocorePlanePair_snd (s : cocoreDomain.snd) :
    ((TopPair.Hom.snd cocorePlanePair) s).val = s.val.val := rfl

/-- The orientation class of the literal closed complex disk relative to its unit circle,
restricted from the fixed positive local complex Thom generator. -/
def cocoreDiskOrientation : cocoreDomain.singularCohomology Rℤ ℤ Rℤ 2 :=
  TopPair.singularCohomologyMap cocorePlanePair 2 complexLocalThomClass

private def punctToCore (i : Fin 8) : punctDisk ⟶ corePair i :=
  TopPair.ofSubsetMap (TopCat.ofHom (cocoreDisk i)) fun s hs h => by
    obtain ⟨p, hp⟩ := h
    have hv := congrArg (fun v : DiskBundle => resolutionMap v.val) (block_injective i hp)
    have hzero : resolutionMap (resolutionZeroSection p) = coneVertex :=
      (exceptionalProjectiveLineHomeomorph.symm p).property
    change resolutionMap (resolutionZeroSection p) =
      resolutionMap (OpenGluing.right resolutionTransition (s.val, 0)) at hv
    rw [hzero, resolutionMap_right] at hv
    exact hs ((resolutionMapRight_eq_vertex_iff _).mp hv.symm)

private theorem mem_openFiber (s : OpenDisk) :
    (oppositeFiber (openInUnit s)).val ∈ openDiskBundle := by
  change ‖(resolutionMap (OpenGluing.right resolutionTransition (s.val, 0))).val‖ < 1
  rw [norm_blowdown_right]
  simpa [chartRadius] using mem_ball_zero_iff.mp s.property

private def openFiber : C(OpenDisk, openDiskBundle) where
  toFun s := ⟨(oppositeFiber (openInUnit s)).val, mem_openFiber s⟩
  continuous_toFun := (continuous_subtype_val.comp
    (oppositeFiber.continuous.comp openInUnit.continuous)).subtype_mk mem_openFiber

private def openFiberPair : transverseSource ⟶ normalPair :=
  TopPair.ofSubsetMap (TopCat.ofHom openFiber) fun s hs => by
    change resolutionMap (OpenGluing.right resolutionTransition (s.val, 0)) ≠ coneVertex
    rw [resolutionMap_right, Ne, resolutionMapRight_eq_vertex_iff]
    exact hs

private abbrev pull {P Q : TopPair} (f : P ⟶ Q) :=
  TopPair.singularCohomologyMap (R := Rℤ) (k := ℤ) (M := Rℤ) f 2

private theorem pull_comp {P Q T : TopPair} (f : P ⟶ Q) (g : Q ⟶ T)
    (c : T.singularCohomology Rℤ ℤ Rℤ 2) : pull (f ≫ g) c = pull f (pull g c) := by
  simp only [pull, TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply]

private theorem punctToCore_Thom (i : Fin 8) :
    pull (punctToCore i) (coreThomClass i) = pull punctToPlane complexLocalThomClass := by
  apply (asIso (pull openToUnit)).toLinearEquiv.injective
  change pull openToUnit (pull (punctToCore i) (coreThomClass i)) =
    pull openToUnit (pull punctToPlane complexLocalThomClass)
  let f := TopPair.excisionMap (openDiskBundle : Set Resolution) resolutionThomComplement
  have h₁ : openToUnit ≫ punctToCore i = openFiberPair ≫ tubePair i := by
    apply TopPair.hom_ext_of_fst
    rfl
  have h₂ : openFiberPair ≫ f = (openToUnit ≫ punctToPlane) ≫ resolutionRightFiberPairMap 0 := by
    apply TopPair.hom_ext_of_fst
    ext s
    change OpenDisk at s
    exact (resolutionRightFiberPairMap_fst 0 s.val).symm
  calc
    _ = pull (openToUnit ≫ punctToCore i) (coreThomClass i) :=
      (pull_comp openToUnit (punctToCore i) _).symm
    _ = pull (openFiberPair ≫ tubePair i) (coreThomClass i) :=
      congrArg (fun k : transverseSource ⟶ corePair i => pull k (coreThomClass i)) h₁
    _ = pull openFiberPair (pull f resolutionThomClass) :=
      (pull_comp openFiberPair (tubePair i) _).trans (congrArg (pull openFiberPair)
        (coreThomClass_restrict i))
    _ = pull (openFiberPair ≫ f) resolutionThomClass := (pull_comp openFiberPair f _).symm
    _ = pull ((openToUnit ≫ punctToPlane) ≫ resolutionRightFiberPairMap 0) resolutionThomClass :=
      congrArg (fun k : transverseSource ⟶ resolutionThomPair => pull k resolutionThomClass) h₂
    _ = pull (openToUnit ≫ punctToPlane) complexLocalThomClass :=
      (pull_comp (openToUnit ≫ punctToPlane) (resolutionRightFiberPairMap 0) _).trans
        (congrArg (pull (openToUnit ≫ punctToPlane)) (resolutionThomClass_right_fiber 0))
    _ = _ := pull_comp openToUnit punctToPlane _

theorem cocorePair_own_class (i : Fin 8) :
    pull (cocorePair i) (relativeCoreClass i) = cocoreDiskOrientation := by
  have h : cocorePair i ≫ boundaryToCore i = circleToPunct ≫ punctToCore i := by
    apply TopPair.hom_ext_of_fst
    rfl
  change pull (cocorePair i) (pull (boundaryToCore i) (coreThomClass i)) = _
  rw [← pull_comp, h, pull_comp, punctToCore_Thom]
  exact (pull_comp circleToPunct punctToPlane complexLocalThomClass).symm

end Smoothability.EightPlumbing

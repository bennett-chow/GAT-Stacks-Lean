import Continuation.KirbySiebenmannE8Intersection.Edge
import Smoothability.Topology.OpenEmbeddingExcision

/-! Whole adjacent-core pullback of the original integral class, normalized in its complex port. -/
noncomputable section
open CategoryTheory Set Metric Topology
namespace Smoothability.EightPlumbing
open Kummer TauCeti

local instance adjacentLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ

abbrev pointPair (i : Fin 8) := TopPair.ofSubset (X := TopCat.of ProjectiveLine) ({center i}ᶜ)

private def portChart (i : Fin 8) : C(OpenDisk, ProjectiveLine) :=
  projectiveLineLeft.comp ⟨fun x : OpenDisk => baseCoord i x.val, by
    change Continuous (fun x : OpenDisk => (4 * (i.val : ℂ) + x.val) / 32); fun_prop⟩

private theorem portChart_injective (i : Fin 8) : Function.Injective (portChart i) := by
  intro u v h
  have he := projectiveLineLeft_injective h
  apply Subtype.ext
  exact add_left_cancel ((div_left_inj' (by norm_num : (32 : ℂ) ≠ 0)).mp he)

private theorem isOpenEmbedding_portChart (i : Fin 8) : IsOpenEmbedding (portChart i) := by
  let e : ℂ ≃ₜ ℂ := {
    toFun := baseCoord i
    invFun := fun z => 32 * z - 4 * (i.val : ℂ)
    left_inv := by intro z; dsimp [baseCoord]; ring
    right_inv := by intro z; dsimp [baseCoord]; ring
    continuous_toFun := by change Continuous (fun z : ℂ => (4 * (i.val : ℂ) + z) / 32); fun_prop
    continuous_invFun := by fun_prop }
  exact isOpenEmbedding_projectiveLineLeft.comp (e.isOpenEmbedding.comp
    (isOpen_ball (x := (0 : ℂ)) (ε := 1)).isOpenEmbedding_subtypeVal)

private theorem portChart_complement (i : Fin 8) (z : OpenDisk) :
    (z : ℂ) ≠ 0 ↔ portChart i z ∈ ({center i}ᶜ : Set ProjectiveLine) := by
  change (z : ℂ) ≠ 0 ↔ portChart i z ≠ portChart i openOrigin
  exact not_congr ⟨fun h => congrArg (portChart i) (Subtype.ext h),
    fun h => congrArg (fun a : OpenDisk => a.val) (portChart_injective i h)⟩

def portPairMap (i : Fin 8) : transverseSource ⟶ pointPair i :=
  TopPair.ofSubsetMap (TopCat.ofHom (portChart i)) fun z => (portChart_complement i z).mp

private instance portPair_isIso (i : Fin 8) :
    IsIso (TopPair.singularCohomologyMap (R := Rℤ) (k := ℤ) (M := Rℤ) (portPairMap i) 2) := by
  apply isIso_singularCohomologyMap_openEmbedding_ofSubset Rℤ Rℤ (TopCat.ofHom (portChart i))
    (isOpenEmbedding_portChart i) (portChart_complement i) isClosed_singleton.isOpen_compl
  apply eq_univ_of_forall
  intro p
  by_cases h : p = center i
  · exact Or.inl ⟨openOrigin, h.symm⟩
  · exact Or.inr h

/-- Positive integral coordinate on the whole projective line relative to a specified port. -/
def pointCoordinate (i : Fin 8) : (pointPair i).singularCohomology Rℤ ℤ Rℤ 2 ≃ₗ[ℤ] ℤ :=
  (asIso (TopPair.singularCohomologyMap (portPairMap i) 2)).toLinearEquiv.trans transverseCoordinate

def adjacentCorePair {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j) :
    pointPair i ⟶ corePair i :=
  TopPair.ofSubsetMap (TopCat.ofHom (core j)) fun p hp h => by
    obtain ⟨q, hq⟩ := h
    exact hp (((core_eq_iff ha.ne q p).mp hq).2.2)

private theorem portPairMap_comp {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j) :
    portPairMap i ≫ adjacentCorePair ha = edgePair i j := by
  apply TopPair.hom_ext_of_fst
  ext v
  change OpenDisk at v
  exact (edgePair_fst ha v).symm

/-- The original supported class pulled to the entire other core has positive unit coordinate. -/
theorem adjacentCorePair_coordinate {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j) :
    pointCoordinate i
      (TopPair.singularCohomologyMap (adjacentCorePair ha) 2 (coreThomClass i)) = 1 := by
  have hc := ConcreteCategory.congr_hom
    (TopPair.singularCohomologyMap_comp (R := Rℤ) (k := ℤ) (M := Rℤ)
      (portPairMap i) (adjacentCorePair ha) 2) (coreThomClass i)
  rw [portPairMap_comp] at hc
  exact (congrArg transverseCoordinate hc.symm).trans (coreThomClass_transverse_coordinate i j)

/-- The absolute pullback on the whole adjacent projective line is the absolute image
of the +1 integral local orientation class at the actual geometric crossing. -/
theorem coreClass_pullback_adjacent {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j) :
    singularModuleCohomologyMap ℤ 2 (core j) (coreClass i) =
      (pointPair i).singularCohomologyπ Rℤ ℤ Rℤ 2 ((pointCoordinate i).symm 1) := by
  have h := ConcreteCategory.congr_hom ((pointPair i).singularCohomologyπ_naturality
    (R := Rℤ) (k := ℤ) (M := Rℤ) (adjacentCorePair ha) 2) (coreThomClass i)
  exact h.trans (congrArg ((pointPair i).singularCohomologyπ Rℤ ℤ Rℤ 2)
    ((pointCoordinate i).eq_symm_apply.mpr (adjacentCorePair_coordinate ha)))

end Smoothability.EightPlumbing

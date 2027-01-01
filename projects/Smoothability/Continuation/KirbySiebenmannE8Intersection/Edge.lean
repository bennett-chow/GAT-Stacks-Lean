import Continuation.KirbySiebenmannE8Intersection.Supported
import Continuation.KirbySiebenmannE8Intersection.LocalIndex

/-! Evaluation of the supported global core class on an actual adjacent oriented coordinate disk. -/
noncomputable section
open CategoryTheory Set Metric
namespace Smoothability.EightPlumbing
open Kummer TauCeti

local instance edgeModuleCatLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ

private def fiberInTube (j : Fin 8) : C(OpenDisk, openDiskBundle) where
  toFun v := ⟨(openWindow j (openOrigin, v)).val, by
    change ‖(resolutionMap (window j (_, _)).val).val‖ < 1
    rw [norm_resolutionMap_window]
    exact mem_ball_zero_iff.mp v.property⟩
  continuous_toFun := (continuous_subtype_val.comp
    ((openWindow j).continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _

private def axisPair (j : Fin 8) : transverseSource ⟶ normalPair :=
  TopPair.ofSubsetMap (TopCat.ofHom (fiberInTube j)) fun v hv => by
    change resolutionMap (OpenGluing.left resolutionTransition
      ((v : ℂ), baseCoord j 0)) ≠ coneVertex
    rw [resolutionMap_left, Ne, resolutionMapLeft_eq_vertex_iff]
    exact hv

private theorem axisPair_comp (j : Fin 8) :
    axisPair j ≫ TopPair.excisionMap (openDiskBundle : Set Resolution) resolutionThomComplement =
      transversePair j := by
  apply TopPair.hom_ext_of_fst
  ext v
  change OpenDisk at v
  change OpenGluing.left resolutionTransition ((v : ℂ), baseCoord j 0) =
    TopPair.Hom.fst (resolutionLeftFiberPairMap (baseCoord j 0)) (v : ℂ)
  exact (resolutionLeftFiberPairMap_fst _ _).symm

/-- The disk in the other embedded curve, as a genuine supported pair map into the plumbing. -/
def edgePair (i j : Fin 8) : transverseSource ⟶ corePair i := axisPair j ≫ tubePair i

theorem edgePair_fst {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j) (v : OpenDisk) :
    TopPair.Hom.fst (edgePair i j) v = core j (projectiveLineLeft (baseCoord i v)) :=
  (transversePair_on_adjacent_core ha v).2

private theorem pairPullback_comp {P Q S : TopPair} (f : P ⟶ Q) (g : Q ⟶ S)
    (a : S.singularCohomology Rℤ ℤ Rℤ 2) :
    TopPair.singularCohomologyMap (f ≫ g) 2 a = TopPair.singularCohomologyMap f 2
      (TopPair.singularCohomologyMap g 2 a) := by
  simp only [TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply]

/-- The relative integral Thom class of the whole i-th sphere has +1 winding on the
port-j normal disk, which on an edge is the actual adjacent core by edgePair_fst. -/
theorem coreThomClass_transverse_coordinate (i j : Fin 8) :
    transverseCoordinate
      (TopPair.singularCohomologyMap (edgePair i j) 2 (coreThomClass i)) = 1 := by
  let f := TopPair.excisionMap (openDiskBundle : Set Resolution) resolutionThomComplement
  let A := TopPair.singularCohomologyMap (R := Rℤ) (k := ℤ) (M := Rℤ) (axisPair j) 2
  have h₁ := pairPullback_comp (axisPair j) (tubePair i) (coreThomClass i)
  have h₂ := congrArg A (coreThomClass_restrict i)
  have h₃ := pairPullback_comp (axisPair j) f resolutionThomClass
  have h₄ := congrArg (fun p : transverseSource ⟶ resolutionThomPair =>
    TopPair.singularCohomologyMap p 2 resolutionThomClass) (axisPair_comp j)
  exact (congrArg transverseCoordinate (h₁.trans (h₂.trans (h₃.symm.trans h₄)))).trans
    (transversePair_thom_coordinate j)

end Smoothability.EightPlumbing

import Continuation.KirbySiebenmannE8Intersection.Tube
import Smoothability.Topology.OpenEmbeddingExcision
import Smoothability.Topology.SupportedIntersection
import Smoothability.Kummer.ResolutionThomFibers

/-! Supported integral classes of the actual embedded core curves on the plumbed quotient. -/
noncomputable section
open CategoryTheory Set Topology
namespace Smoothability.EightPlumbing
open Kummer TauCeti

local instance : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ

/-- The actual whole plumbing space relative to the complement of its i-th embedded sphere. -/
abbrev corePair (i : Fin 8) := TopPair.ofSubset (X := TopCat.of Plumbing) (range (core i))ᶜ

/-- The open disk bundle relative to its original punctured normal fibers. -/
abbrev normalPair := TopPair.interPair (X := TopCat.of Resolution)
  (openDiskBundle : Set Resolution) resolutionThomComplement

private theorem mem_core_of_tube_iff (i : Fin 8) (x : openDiskBundle) :
    tube i x ∈ range (core i) ↔ resolutionMap x.val = coneVertex := by
  constructor
  · rintro ⟨p, hp⟩
    have he := congrArg (fun t : DiskBundle => t.val) (block_injective i hp)
    have hs : resolutionMap (resolutionZeroSection p) = coneVertex :=
      (exceptionalProjectiveLineHomeomorph.symm p).property
    exact (congrArg resolutionMap he).symm.trans hs
  · intro h
    let y : ExceptionalFibre := ⟨x.val, h⟩
    refine ⟨exceptionalProjectiveLineHomeomorph y, congrArg (block i) (Subtype.ext ?_)⟩
    exact congrArg (fun t : ExceptionalFibre => t.val)
      (exceptionalProjectiveLineHomeomorph.symm_apply_apply y)

private theorem tube_maps_complement (i : Fin 8) (x : openDiskBundle) :
    x.val ∈ resolutionThomComplement ↔ tube i x ∈ (range (core i))ᶜ :=
  not_congr (mem_core_of_tube_iff i x).symm

/-- The original tubular chart, regarded as a map of supported pairs. -/
def tubePair (i : Fin 8) : normalPair ⟶ corePair i :=
  TopPair.ofSubsetMap (TopCat.ofHom (tube i)) fun x => (tube_maps_complement i x).mp

private instance tubePair_isIso (i : Fin 8) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := Rℤ) (k := ℤ) (M := Rℤ) (tubePair i) n) := by
  apply isIso_singularCohomologyMap_openEmbedding_ofSubset Rℤ Rℤ (TopCat.ofHom (tube i))
    (isOpenEmbedding_tube i) (tube_maps_complement i)
    (isClosedEmbedding_core i).isClosed_range.isOpen_compl
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ range (core i)
  · exact Or.inl (range_core_subset_tube i hx)
  · exact Or.inr hx

/-- Restrict the degree-minus-two bundle's actual Thom class to its open unit disk. -/
def normalThomClass : normalPair.singularCohomology Rℤ ℤ Rℤ 2 :=
  TopPair.singularCohomologyMap (TopPair.excisionMap (openDiskBundle : Set Resolution)
    resolutionThomComplement) 2 resolutionThomClass

/-- The integral class on the actual plumbed space supported on the i-th whole core. -/
def coreThomClass (i : Fin 8) : (corePair i).singularCohomology Rℤ ℤ Rℤ 2 :=
  (asIso (TopPair.singularCohomologyMap (tubePair i) 2)).toLinearEquiv.symm normalThomClass

theorem coreThomClass_restrict (i : Fin 8) :
    TopPair.singularCohomologyMap (tubePair i) 2 (coreThomClass i) = normalThomClass :=
  (asIso (TopPair.singularCohomologyMap (tubePair i) 2)).toLinearEquiv.apply_symm_apply _

/-- Its image on the original absolute integral singular cohomology of the plumbing. -/
def coreClass (i : Fin 8) : singularModuleCohomology ℤ 2 Plumbing :=
  (corePair i).singularCohomologyπ Rℤ ℤ Rℤ 2 (coreThomClass i)

/-- On a distinct nonadjacent whole core the integral pullback vanishes. -/
theorem coreClass_pullback_nonedge {i j : Fin 8} (hij : i ≠ j)
    (hna : ¬e8Plumbing.toSimpleGraph.Adj i j) :
    singularModuleCohomologyMap ℤ 2 (core j) (coreClass i) = 0 := by
  have hm (p : ProjectiveLine) : core j p ∉ range (core i) := by
    rintro ⟨q, he⟩
    exact hna (((core_eq_iff hij q p).mp he).1)
  let f : C(ProjectiveLine, ↥(range (core i))ᶜ) :=
    ⟨fun p => ⟨core j p, hm p⟩, (core j).continuous.subtype_mk _⟩
  exact relativeCohomology_absolute_pullback_zero ℤ (corePair i) 2 (TopCat.ofHom f)
    (TopCat.ofHom (core j)) rfl (coreThomClass i)

end Smoothability.EightPlumbing

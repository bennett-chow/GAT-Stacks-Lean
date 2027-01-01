import Continuation.KirbySiebenmannE8RelativeCores.Relative
import Continuation.KirbySiebenmannE8PlumbingBoundary.SingleBlock

/-! Eight actual meridian disks of the compact plumbing relative to its exposed boundary. -/
noncomputable section
open Set Topology Metric CategoryTheory
namespace Smoothability.EightPlumbing
open Kummer TauCeti

/-- A full fiber in the opposite affine chart, over the point at infinity of every port chart. -/
def oppositeFiber : C(UnitDisk, DiskBundle) where
  toFun s := ⟨OpenGluing.right resolutionTransition (s.val, 0),
    Or.inr ⟨(s.val, 0), ⟨s.property, by simp⟩, rfl⟩⟩
  continuous_toFun := ((OpenGluing.right resolutionTransition).continuous.comp
    (continuous_subtype_val.prodMk continuous_const)).subtype_mk _

private theorem opposite_not_left (s : UnitDisk) (b : ℂ) :
    resolutionBase (oppositeFiber s).val ≠ projectiveLineLeft b := by
  change resolutionBase (OpenGluing.right resolutionTransition (s.val, 0)) ≠ _
  rw [resolutionBase_right]
  intro h
  obtain ⟨hb, he⟩ := (projectiveLineLeft_eq_right_iff b 0).mp h.symm
  exact (inv_ne_zero hb) he.symm

theorem oppositeFiber_single (i : Fin 8) (s : UnitDisk) :
    block i (oppositeFiber s) ∈ singleBlockSite i := by
  apply (mem_singleBlockSite i _).mpr
  rintro j hji ⟨w, hw⟩
  obtain ⟨_, z, he, _⟩ := (block_eq_iff hji.symm _ _).mp hw.symm
  have hb : resolutionBase (window j z).val = projectiveLineLeft (baseCoord j z.1) :=
    resolutionBase_left (z.2.val, baseCoord j z.1.val)
  exact opposite_not_left s _ ((congrArg (fun d : DiskBundle => resolutionBase d.val) he).trans hb)

def cocoreDisk (i : Fin 8) : C(UnitDisk, Plumbing) := (block i).comp oppositeFiber

theorem isClosedEmbedding_cocoreDisk (i : Fin 8) : IsClosedEmbedding (cocoreDisk i) := by
  apply (cocoreDisk i).continuous.isClosedEmbedding
  intro s t h
  have h' := (OpenGluing.isOpenEmbedding_right resolutionTransition).injective
    (congrArg (fun d : DiskBundle => d.val) (block_injective i h))
  exact Subtype.ext (congrArg Prod.fst h')

theorem cocoreDisk_mem_exposedFaces (i : Fin 8) (s : UnitDisk) :
    cocoreDisk i s ∈ exposedFaces ↔ ‖(s : ℂ)‖ = 1 := by
  have h := singleBlock_exposed_iff i ⟨oppositeFiber s, oppositeFiber_single i s⟩
  change _ ↔ ‖(resolutionMap (OpenGluing.right resolutionTransition (s.val, 0))).val‖ = 1 at h
  rw [norm_blowdown_right] at h
  change block i (oppositeFiber s) ∈ exposedFaces ↔ _
  simpa [chartRadius] using h

/-- The actual compact cocore disks are pairwise disjoint and avoid all other core spheres. -/
theorem cocoreDisk_avoids_other_block {i j : Fin 8} (hij : i ≠ j) (s : UnitDisk) :
    cocoreDisk i s ∉ range (block j) :=
  (mem_singleBlockSite i _).mp (oppositeFiber_single i s) j hij.symm

abbrev cocoreDomain := TopPair.ofSubset (X := TopCat.of UnitDisk) {s | ‖(s : ℂ)‖ = 1}

def cocorePair (i : Fin 8) : cocoreDomain ⟶ plumbingBoundaryPair :=
  TopPair.ofSubsetMap (TopCat.ofHom (cocoreDisk i))
    fun s hs => (cocoreDisk_mem_exposedFaces i s).mpr hs

end Smoothability.EightPlumbing

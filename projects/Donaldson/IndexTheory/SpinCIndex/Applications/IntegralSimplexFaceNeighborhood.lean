import DifferentialGeometry.Topology.Simplex.BoundaryRetraction
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCharts

/-!
# The interior of one simplex face is open in the simplex boundary

This is the actual opposite-face inclusion, retaining the original barycentric
coordinates and vertex order. Its restriction to the relative face interior is
a homeomorphism onto an open subset of the boundary. Consequently the original
map induces an isomorphism on local integral homology at each interior point.
This is a geometric ingredient for model primitivity, not that proof itself.
-/
noncomputable section
open CategoryTheory TopologicalSpace Set ContinuousMap
open DifferentialGeometry DifferentialGeometry.Topology
open Convexity.StdSimplex
namespace IndexTheory.SpinCIndex.IntegralSimplexFaceNeighborhood

def simplexFaceInterior (n : ℕ) : Set (coordinateSet ℝ (Fin (n + 1))) :=
  {x | ∀ i, 0 < x.val i}

def simplexBoundaryFacePatch (n : ℕ) : Set (Simplex.boundary (Fin (n + 2))) :=
  {x | ∀ i : Fin (n + 1), 0 < x.val.val i.succ}

def simplexOppositeFace (n : ℕ) :
    C(coordinateSet ℝ (Fin (n + 1)), Simplex.boundary (Fin (n + 2))) where
  toFun x := ⟨⟨Fin.cons 0 x.val, by
    constructor
    · intro i
      exact Fin.cases (by norm_num) (fun j => x.property.1 j) i
    · simpa [Fin.sum_univ_succ] using x.property.2⟩, ⟨0, rfl⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact Fin.cases continuous_const
      (fun j => (continuous_apply j).comp continuous_subtype_val) i

theorem simplexFaceInterior_isOpen (n : ℕ) : IsOpen (simplexFaceInterior n) := by
  change IsOpen (Set.ofPred (fun x : coordinateSet ℝ (Fin (n + 1)) => ∀ i, 0 < x.val i))
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

theorem simplexBoundaryFacePatch_isOpen (n : ℕ) : IsOpen (simplexBoundaryFacePatch n) := by
  change IsOpen (Set.ofPred (fun x : Simplex.boundary (Fin (n + 2)) =>
    ∀ i : Fin (n + 1), 0 < x.val.val i.succ))
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (((continuous_apply i.succ).comp continuous_subtype_val).comp
      continuous_subtype_val)

private theorem patch_zero (n : ℕ) (x : simplexBoundaryFacePatch n) : x.val.val.val 0 = 0 := by
  obtain ⟨i, hi⟩ := x.val.property
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact hi
  · exact False.elim ((ne_of_gt (x.property j)) hi)

def simplexFaceInteriorHomeomorph (n : ℕ) : simplexFaceInterior n ≃ₜ simplexBoundaryFacePatch n where
  toFun x := ⟨simplexOppositeFace n x.val, x.property⟩
  invFun x := ⟨⟨fun i => x.val.val.val i.succ,
    fun i => x.val.val.property.1 i.succ, by
      have h := x.val.val.property.2
      rw [Fin.sum_univ_succ, patch_zero n x, zero_add] at h
      exact h⟩, x.property⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact Fin.cases (patch_zero n x).symm (fun _ => rfl) i
  continuous_toFun := ((simplexOppositeFace n).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (((continuous_apply i.succ).comp continuous_subtype_val).comp
      continuous_subtype_val).comp continuous_subtype_val

theorem simplexOppositeFace_injective (n : ℕ) : Function.Injective (simplexOppositeFace n) := by
  intro x y h
  apply Subtype.ext
  funext i
  exact congrArg (fun z : Simplex.boundary (Fin (n + 2)) => z.val.val i.succ) h

theorem simplexOppositeFace_localHomology_bijective (n k : ℕ)
    (x : coordinateSet ℝ (Fin (n + 1))) (hx : x ∈ simplexFaceInterior n) :
    Function.Bijective (integralRelativeHomologyMap k (simplexOppositeFace n)
      (show MapsTo (simplexOppositeFace n) ({x}ᶜ : Set _) ({simplexOppositeFace n x}ᶜ : Set _)
        from fun _ hy => (simplexOppositeFace_injective n).ne hy)) := by
  let f := simplexOppositeFace n
  let e := simplexFaceInteriorHomeomorph n
  have hUV : MapsTo f (simplexFaceInterior n) (simplexBoundaryFacePatch n) := fun _ hy => hy
  let Jx := integralLocalHomologyNeighborhoodIso k x (simplexFaceInterior n)
    (simplexFaceInterior_isOpen n) hx
  let Jy := integralLocalHomologyNeighborhoodIso k (f x) (simplexBoundaryFacePatch n)
    (simplexBoundaryFacePatch_isOpen n) (hUV hx)
  let L := integralLocalHomologyHomeomorphIso k e (⟨x, hx⟩ : simplexFaceInterior n)
  have h := integralLocalHomologyNeighborhoodIso_map k f x
    (show MapsTo f ({x}ᶜ : Set _) ({f x}ᶜ : Set _)
      from fun _ hy => (simplexOppositeFace_injective n).ne hy)
    (simplexFaceInterior n) (simplexBoundaryFacePatch n)
    (simplexFaceInterior_isOpen n) (simplexBoundaryFacePatch_isOpen n) hUV hx
  change (integralRelativeHomologyMap k f _).comp Jx.hom.hom =
    Jy.hom.hom.comp L.hom.hom at h
  have hcomp : Function.Bijective ((integralRelativeHomologyMap k f
      (show MapsTo f ({x}ᶜ : Set _) ({f x}ᶜ : Set _)
        from fun _ hy => (simplexOppositeFace_injective n).ne hy)).comp Jx.hom.hom) := by
    rw [h]
    exact Jy.toLinearEquiv.bijective.comp L.toLinearEquiv.bijective
  exact (Function.Bijective.of_comp_iff _ Jx.toLinearEquiv.bijective).mp hcomp

end IndexTheory.SpinCIndex.IntegralSimplexFaceNeighborhood

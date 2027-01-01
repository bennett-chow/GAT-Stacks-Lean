import Continuation.DeterminantThom.Calibration.Primitivity.IntegralSingularRelativeSimplex
import Continuation.DeterminantThom.Calibration.Primitivity.IntegralSimplexFaceNeighborhood
import Continuation.DeterminantThom.Calibration.Primitivity.SimplexFace

/-! Original integral model-simplex primitivity and positive Thom normalization. -/


noncomputable section
open CategoryTheory Set ContinuousMap
open DifferentialGeometry DifferentialGeometry.Topology Convexity.StdSimplex
namespace IndexTheory.SpinCIndex.IntegralCoordinateSimplex
open IntegralSingularRelativeSimplex IntegralSimplexFaceNeighborhood

def coordinateSimplex (n : ℕ) : integralSingularSimplex n (coordinateSet ℝ (Fin (n + 1))) :=
  (integralSingularSimplexEquiv n _).symm
    ⟨coordinateHomeomorph ℝ (Fin (n + 1)), (coordinateHomeomorph ℝ (Fin (n + 1))).continuous⟩

theorem coordinateSimplex_face_apply (n : ℕ) (i : Fin (n + 2))
    (t : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    integralSingularSimplexEquiv n (coordinateSet ℝ (Fin (n + 2)))
      ((TopCat.toSSet.obj (TopCat.of (coordinateSet ℝ (Fin (n + 2))))).δ i
        (coordinateSimplex (n + 1))) t =
      coordinateMap i.succAbove (coordinateEquiv ℝ (Fin (n + 1)) t) := by
  change (TopCat.of (coordinateSet ℝ (Fin (n + 2)))).toSSetObjEquiv _
    ((TopCat.toSSet.obj (TopCat.of (coordinateSet ℝ (Fin (n + 2))))).δ i
      (coordinateSimplex (n + 1))) t = _
  rw [TopCat.toSSetObjEquiv_δ_apply]
  exact coordinateEquiv_map i.succAbove t

private theorem faces_boundary (n : ℕ) :
    ∀ i : Fin (n + 2), range (integralSingularSimplexEquiv n (coordinateSet ℝ (Fin (n + 2)))
      ((TopCat.toSSet.obj (TopCat.of (coordinateSet ℝ (Fin (n + 2))))).δ i
        (coordinateSimplex (n + 1)))) ⊆ Simplex.boundary (Fin (n + 2)) := by
  intro i _ ht
  obtain ⟨t, rfl⟩ := ht
  rw [coordinateSimplex_face_apply]
  exact ⟨i, Simplex.map_succAbove_apply_pivot i _⟩

def coordinateBoundaryClass (n : ℕ) :
    integralRelativeHomology (n + 1) (Simplex.boundary (Fin (n + 2))) :=
  relativeSimplexClass n (Simplex.boundary (Fin (n + 2))) (coordinateSimplex (n + 1))
    (faces_boundary n)

def coordinatePointClass (n : ℕ) :
    integralLocalHomology (n + 1) (coordinateBarycenter : coordinateSet ℝ (Fin (n + 2))) :=
  relativeSimplexClass n ({coordinateBarycenter}ᶜ : Set _) (coordinateSimplex (n + 1))
    (fun i _ hx => Simplex.boundary_ne_barycenter (faces_boundary n i hx))

def coordinateBoundaryCycle (n : ℕ) :
    LinearMap.ker ((integralSingularChains (Simplex.boundary (Fin (n + 2)))).sc n).g.hom :=
  boundaryCycle n (Simplex.boundary (Fin (n + 2))) (coordinateSimplex (n + 1)) (faces_boundary n)

def boundaryFace (n : ℕ) (i : Fin (n + 2)) :
    C(coordinateSet ℝ (Fin (n + 1)), Simplex.boundary (Fin (n + 2))) :=
  ⟨fun x => ⟨coordinateMap i.succAbove x, ⟨i, Simplex.map_succAbove_apply_pivot i x⟩⟩,
    (continuous_coordinateMap i.succAbove).subtype_mk _⟩

theorem boundaryFace_zero (n : ℕ) : boundaryFace n 0 = simplexOppositeFace n := by
  ext x i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Simplex.map_succAbove_apply_pivot 0 x
  · exact Simplex.map_succAbove_apply_image 0 x j

theorem coordinateBoundaryCycle_val (n : ℕ) :
    (coordinateBoundaryCycle n).val = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
      (integralSingularChainMap (boundaryFace n i)).f n (integralSimplexChain n (coordinateSimplex
        n)) := by
  change (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • integralSimplexChain n
    (integralSingularSimplexRestriction n (Simplex.boundary (Fin (n + 2))) _ (faces_boundary n i)))
      = _
  apply Finset.sum_congr rfl
  intro i _
  rw [integralSimplexChain_map]
  congr 2
  apply (integralSingularSimplexEquiv n _).injective
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  exact coordinateSimplex_face_apply n i t

theorem connecting_coordinateBoundaryClass (n : ℕ) :
    integralRelativeConnecting n (Simplex.boundary (Fin (n + 2))) (coordinateBoundaryClass n) =
      moduleHomologyClass ((integralSingularChains (Simplex.boundary (Fin (n + 2)))).sc n)
        (coordinateBoundaryCycle n) :=
  connecting_relativeSimplexClass n _ _ (faces_boundary n)

end IndexTheory.SpinCIndex.IntegralCoordinateSimplex

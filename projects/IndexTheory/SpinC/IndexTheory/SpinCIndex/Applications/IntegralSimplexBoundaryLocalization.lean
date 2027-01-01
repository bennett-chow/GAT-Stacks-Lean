import IndexTheory.SpinCIndex.Applications.IntegralCoordinateSimplex
import IndexTheory.SpinCIndex.Applications.IntegralSimplexBoundaryPuncture

/-!
# The original boundary class localizes to the original opposite face

At the barycentre of the opposite face, every other face is carried by the
point complement. Thus the actual relative chain projection kills precisely
those terms and retains face zero with coefficient +1. This is the chain
calculation for a geometric induction, not a primitivity assumption.
-/
noncomputable section
open CategoryTheory Set ContinuousMap
open DifferentialGeometry DifferentialGeometry.Topology Convexity.StdSimplex
namespace IndexTheory.SpinCIndex.IntegralSimplexBoundaryLocalization
open IntegralSingularRelativeSimplex IntegralSimplexFaceNeighborhood IntegralCoordinateSimplex

def oppositeFaceCenter (n : ℕ) : Simplex.boundary (Fin (n + 2)) :=
  simplexOppositeFace n coordinateBarycenter

private theorem face_ne_center (n : ℕ) (i : Fin (n + 2)) (hi : i ≠ 0)
    (x : coordinateSet ℝ (Fin (n + 1))) : boundaryFace n i x ≠ oppositeFaceCenter n := by
  intro h
  have hz : (boundaryFace n i x).val.val i = 0 := Simplex.map_succAbove_apply_pivot i x
  have hp : 0 < (oppositeFaceCenter n).val.val i := by
    obtain ⟨j, rfl⟩ := (Fin.eq_zero_or_eq_succ i).resolve_left hi
    change 0 < (Fintype.card (Fin (n + 1)) : ℝ)⁻¹
    positivity
  rw [h] at hz
  exact (ne_of_gt hp) hz

theorem relativeProjection_coordinateBoundaryCycle (n : ℕ) :
    ((integralRelativeChainSequence ({oppositeFaceCenter n}ᶜ : Set _)).g.f n)
      (coordinateBoundaryCycle n).val =
    ((integralRelativeChainSequence ({oppositeFaceCenter n}ᶜ : Set _)).g.f n)
      ((integralSingularChainMap (simplexOppositeFace n)).f n
        (integralSimplexChain n (coordinateSimplex n))) := by
  have hv (i : Fin (n + 2)) (hi : i ≠ 0) :
      ((integralRelativeChainSequence ({oppositeFaceCenter n}ᶜ : Set _)).g.f n)
        ((integralSingularChainMap (boundaryFace n i)).f n
          (integralSimplexChain n (coordinateSimplex n))) = 0 := by
    rw [integralSimplexChain_map]
    apply relativeProjection_simplex_eq_zero
    rintro _ ⟨t, rfl⟩
    rw [integralSingularSimplexMap_apply]
    exact face_ne_center n i hi _
  rw [coordinateBoundaryCycle_val]
  erw [map_sum]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul]
  have hrest : ∑ j : Fin (n + 1),
      ((integralRelativeChainSequence ({oppositeFaceCenter n}ᶜ : Set _)).g.f n)
        ((-1 : ℤ) ^ j.succ.val •
          (integralSingularChainMap (boundaryFace n j.succ)).f n
            (integralSimplexChain n (coordinateSimplex n))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    erw [map_zsmul, hv j.succ (Fin.succ_ne_zero j)]
    exact zsmul_zero _
  rw [hrest, add_zero, boundaryFace_zero]

theorem absoluteToLocal_coordinateBoundaryClass (n : ℕ) :
    integralAbsoluteToRelative (n + 1) ({oppositeFaceCenter (n + 1)}ᶜ : Set _)
      (moduleHomologyClass ((integralSingularChains (Simplex.boundary (Fin (n + 3)))).sc (n + 1))
        (coordinateBoundaryCycle (n + 1))) =
    integralRelativeHomologyMap (n + 1) (simplexOppositeFace (n + 1))
      (show MapsTo (simplexOppositeFace (n + 1)) ({coordinateBarycenter}ᶜ : Set _)
        ({oppositeFaceCenter (n + 1)}ᶜ : Set _)
        from fun _ hx => (simplexOppositeFace_injective (n + 1)).ne hx)
      (coordinatePointClass n) := by
  let f := simplexOppositeFace (n + 1)
  have hf : MapsTo f ({coordinateBarycenter}ᶜ : Set _) ({oppositeFaceCenter (n + 1)}ᶜ : Set _) :=
    fun _ hx => (simplexOppositeFace_injective (n + 1)).ne hx
  change HomologicalComplex.homologyMap
    (integralRelativeChainSequence ({oppositeFaceCenter (n + 1)}ᶜ : Set _)).g (n + 1)
      (moduleHomologyClass _ _) =
    HomologicalComplex.homologyMap (integralRelativeChainMap f hf) (n + 1)
      (moduleHomologyClass _ _)
  erw [moduleHomologyClass_map ((HomologicalComplex.shortComplexFunctor _ _ (n + 1)).map
      (integralRelativeChainSequence ({oppositeFaceCenter (n + 1)}ᶜ : Set _)).g),
    moduleHomologyClass_map ((HomologicalComplex.shortComplexFunctor _ _ (n + 1)).map
      (integralRelativeChainMap f hf))]
  apply congrArg (moduleHomologyClass _)
  apply Subtype.ext
  have h := congrArg (fun k => k.f (n + 1) (integralSimplexChain (n + 1) (coordinateSimplex (n + 1))))
    (integralRelativeSequenceMap f hf).comm₂₃
  change ((integralRelativeChainSequence ({oppositeFaceCenter (n + 1)}ᶜ : Set _)).g.f (n + 1))
    ((integralSingularChainMap f).f (n + 1) (integralSimplexChain (n + 1) (coordinateSimplex (n + 1)))) = _ at h
  exact (relativeProjection_coordinateBoundaryCycle (n + 1)).trans h

end IndexTheory.SpinCIndex.IntegralSimplexBoundaryLocalization

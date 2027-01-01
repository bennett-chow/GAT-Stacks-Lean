import Continuation.KirbySiebenmannSplitVanishing.Frame
import Continuation.KirbySiebenmannFiniteLinearPL.Vanishing
import Continuation.KirbySiebenmannVectorPullback.Tangent
import Continuation.KirbySiebenmannVectorPullback.Pullback

/-! Stable relative classes vanish on real bundles with ordered orthogonal line splittings. -/
noncomputable section
open Bundle CategoryTheory TopologicalSpace Set
namespace Smoothability
open TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
variable {B : TopCat.{0}} [CompactSpace B] [T2Space B] {F ι J : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] [Fintype J]

/-- Ordered lines can be supplied by genuine orthonormal frames on a covering atlas
which span the same line at each index on overlaps. The signs require no choice of orientation. -/
theorem vectorBundleClassifierPullback_zero_of_line_frames
    (U : ι → Opens B) (hU : ∀ x, ∃ i, x ∈ U i)
    (v : ∀ i, (x : U i) → OrthonormalBasis J ℝ (E x.val))
    (hv : ∀ i k, Continuous (fun x : U i => TotalSpace.mk' F x.val (v i x k)))
    (m : F ≃L[ℝ] (J → ℝ))
    (hl : ∀ i j (x : B) (hi : x ∈ U i) (hj : x ∈ U j) k,
      v i ⟨x, hi⟩ k ∈ Submodule.span ℝ {v j ⟨x, hj⟩ k})
    (d : ℕ) (β : (SSet.toTop.obj (topBar F)).singularCohomology R₂ F₂ R₂ d)
    (hβ : TopCat.singularCohomologyMap (SSet.toTop.map (plBarInclusion F)) d β = 0) :
    vectorBundleClassifierPullback F E d β = 0 := by
  let a (i : ι) := orthonormalFrameTrivialization (U i) (v i) (hv i) m
  let c (i : ι) := vectorBundleMicrobundleChart F E (a i)
  have hN (i : ι) : (c i).FillsOverBase ⊤ := vectorBundleMicrobundleChart_fills_top F E (a i)
  obtain ⟨g, hg, _⟩ := existsUnique_chartCechBarMap_pl_lift_of_basis_signs (B := B)
    (Module.Basis.ofEquivFun m.toLinearEquiv) ⊤ c hN (by
      intro i j x hi hj
      refine ⟨(a i).coordChangeL ℝ (a j) x, fun w => ?_, ?_⟩
      · exact ((a i).coordChangeL_apply' (R := ℝ) (a j) ⟨hi, hj⟩ w).symm
      · exact orthonormalFrame_coordChange_basis_signs U v hv m hl i j x hi hj)
  rw [vectorBundleClassifierPullback_eq F E a hU]
  exact chartClassifierPullback_zero_of_pl_lift (M := B) _ hU _ g hg d β hβ

end Smoothability

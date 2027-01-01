import Continuation.KirbySiebenmannSplitVanishing.Vanishing
import Continuation.KirbySiebenmannStableBarPair.Number

/-! Detect the original stable class on any actual pullback admitting ordered line frames. -/
noncomputable section
open CategoryTheory Bundle TopologicalSpace Set
namespace Smoothability
open TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
variable {M B : TopCat.{0}} [CompactSpace M] [T2Space M] [CompactSpace B] [T2Space B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : M → Type} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The usual Riemannian condition on the pullback uses the original fiber metric
and the ordinary pullback topology and trivializations. -/
abbrev PullbackMetricContinuous (g : C(B, M)) : Prop :=
  @IsContinuousRiemannianBundle B _ F _ _ ((g : B → M) *ᵖ E) _
    (fun x => inferInstanceAs (NormedAddCommGroup (E (g x))))
    (fun x => inferInstanceAs (InnerProductSpace ℝ (E (g x))))
    (FiberBundle.pullback (F := F) (E := E) g) (VectorBundle.pullback (𝕜 := ℝ) (F := F) (E := E) g)

/-- An injective ordinary cohomology pullback detects vanishing of the given stable relative
class whenever the actual pullback vector bundle admits local frames in its ordered lines. -/
theorem vectorBundleClassifierPullback_zero_of_detecting_line_frames
    (g : C(B, M)) (hmetric : PullbackMetricContinuous (F := F) (E := E) g)
    (hdet : Function.Injective (TopCat.singularCohomologyMap (R := R₂) (k := F₂) (M := R₂)
      (TopCat.ofHom g) 4)) {ι J : Type} [Fintype J]
    (U : ι → Opens B) (hU : ∀ x, ∃ i, x ∈ U i)
    (v : ∀ i, (x : U i) → OrthonormalBasis J ℝ (E (g x.val)))
    (hv : ∀ i k, Continuous (fun x : U i =>
      TotalSpace.mk' (E := (g : B → M) *ᵖ E) F x.val (v i x k)))
    (m : F ≃L[ℝ] (J → ℝ))
    (hl : ∀ i j (x : B) (hi : x ∈ U i) (hj : x ∈ U j) k,
      v i ⟨x, hi⟩ k ∈ Submodule.span ℝ {v j ⟨x, hj⟩ k})
    (β : (SSet.toTop.obj (stableTopBar F)).singularCohomology R₂ F₂ R₂ 4)
    (hβ : ∃ a : (stableCylinderPair F).singularCohomology R₂ F₂ R₂ 4,
      (stableCylinderPair F).singularCohomologyπ R₂ F₂ R₂ 4 a =
        TopCat.singularCohomologyMap (stableCylinderProjection F) 4 β) :
    vectorBundleClassifierPullback F E 4 (stableBarRestriction F 0 4 β) = 0 := by
  let γ := stableBarRestriction F 0 4 β
  have hz := (relative_lift_iff_restriction_zero (realAxisModel F 0)
    (stableBarRestriction F 0 4 β)).mp (stable_relative_lift_stage F 0 β hβ)
  have h := @vectorBundleClassifierPullback_zero_of_line_frames B _ _ F ι J _ _
    ((g : B → M) *ᵖ E) _ (fun x => inferInstanceAs (NormedAddCommGroup (E (g x))))
    (fun x => inferInstanceAs (InnerProductSpace ℝ (E (g x))))
    (FiberBundle.pullback (F := F) (E := E) g)
    (VectorBundle.pullback (𝕜 := ℝ) (F := F) (E := E) g) hmetric _ U hU v hv m hl 4 γ hz
  have he := ConcreteCategory.congr_hom (vectorBundleClassifierPullback_natural F E g 4) γ
  apply hdet
  exact he.symm.trans (h.trans (map_zero (TopCat.singularCohomologyMap (R := R₂) (k := F₂)
    (M := R₂) (TopCat.ofHom g) 4).hom).symm)

end Smoothability

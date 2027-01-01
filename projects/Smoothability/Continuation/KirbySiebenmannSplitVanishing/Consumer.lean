import Continuation.KirbySiebenmannSplitVanishing.All

/-! A two-line smooth splitting can have independently changing signs on its domain overlaps. -/
noncomputable section
open CategoryTheory Bundle TopologicalSpace Set Smoothability
open Smoothability.TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
variable {B : TopCat.{0}} [CompactSpace B] [T2Space B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

example {ι : Type} (U : ι → Opens B) (hU : ∀ x, ∃ i, x ∈ U i)
    (L : (x : B) → Fin 2 → Submodule ℝ (E x)) (s : (i : ι) → (x : U i) → Fin 2 → E x.val)
    (hc : ∀ i k, Continuous (fun x : U i => TotalSpace.mk' F x.val (s i x k)))
    (hs : ∀ i x k, s i x k ≠ 0) (he : ∀ i x k, Submodule.span ℝ {s i x k} = L x.val k)
    (ho : ∀ i x, Pairwise fun j k => inner ℝ (s i x j) (s i x k) = 0)
    (hsp : ∀ i x, Submodule.span ℝ (range (s i x)) = ⊤) (m : F ≃L[ℝ] (Fin 2 → ℝ))
    (β : (SSet.toTop.obj (stableTopBar F)).singularCohomology R₂ F₂ R₂ 4)
    (a : (stableCylinderPair F).singularCohomology R₂ F₂ R₂ 4)
    (ha : (stableCylinderPair F).singularCohomologyπ R₂ F₂ R₂ 4 a =
      TopCat.singularCohomologyMap (stableCylinderProjection F) 4 β) :
    vectorBundleClassifierPullback F E 4 (stableBarRestriction F 0 4 β) = 0 :=
  vectorBundleClassifierPullback_zero_of_line_generators U hU L s hc hs he ho hsp m 4 _
    ((relative_lift_iff_restriction_zero (realAxisModel F 0) _).mp
      (stable_relative_lift_stage F 0 β ⟨a, ha⟩))

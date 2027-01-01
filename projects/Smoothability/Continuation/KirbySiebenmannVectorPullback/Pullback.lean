import Continuation.KirbySiebenmannVectorPullback.Atlas
import Continuation.KirbySiebenmannVectorPullback.Transitions
import Continuation.KirbySiebenmannClassifierNaturality.Cohomology

/-! Naturality for the original mathlib pullback vector bundle over a continuous base map. -/
noncomputable section
open CategoryTheory Bundle TopologicalSpace Set
namespace Smoothability
open TopologicalHomeomorphismFamily
variable {A B : TopCat.{0}} [CompactSpace A] [T2Space A] [CompactSpace B] [T2Space B]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type)
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] (g : C(A, B))

omit [CompactSpace A] [T2Space A] [CompactSpace B] [T2Space B] [NormedSpace ℝ F]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] in
private theorem pullback_transition (a b : Trivialization F (π F E)) (x : A)
    (hx : g x ∈ a.baseSet) (v : F) :
    ((b.pullback g) ((a.pullback g).toOpenPartialHomeomorph.symm (x, v))).2 =
      (b (a.toOpenPartialHomeomorph.symm (g x, v))).2 := by
  change (b (TotalSpace.mk (g x) (a.symm (g x) v))).2 = _
  rw [a.mk_symm hx]

theorem vectorBundleClassifierPullback_natural (d : ℕ) :
    vectorBundleClassifierPullback (B := A) F ((g : A → B) *ᵖ E) d =
      vectorBundleClassifierPullback F E d ≫ TopCat.singularCohomologyMap (TopCat.ofHom g) d := by
  let D := (g : A → B) *ᵖ E
  let c (i : B) := trivializationAt F E i
  let t (i : B) := (c i).pullback g
  let a (i : B) := vectorBundleMicrobundleChart F D (t i)
  let b (i : B) := vectorBundleMicrobundleChart F E (c i)
  have hA (x : A) : ∃ i, x ∈ (t i).baseSet := ⟨g x, mem_baseSet_trivializationAt F E (g x)⟩
  have hB (x : B) : ∃ i, x ∈ (c i).baseSet := ⟨x, mem_baseSet_trivializationAt F E x⟩
  have h₁ (i : B) : (a i).FillsOverBase ⊤ := vectorBundleMicrobundleChart_fills_top F D (t i)
  have h₂ (i : B) : (b i).FillsOverBase ⊤ := vectorBundleMicrobundleChart_fills_top F E (c i)
  have h := chartCechBarMap_covered_transitions ⊤ ⊤ a b h₁ h₂ (TopCat.ofHom g) id
    (fun _ _ hx => hx) (fun i j x hi _ v => pullback_transition F E g (c i) (c j) x hi v)
  let f := chartCechBarMap (B := B) (E := F) (s := vectorBundleZeroSectionMap F E)
    («π» := vectorBundleProjectionMap F E) ⊤ b h₂
  refine (vectorBundleClassifierPullback_eq F D t hA d).trans ?_
  exact (congrArg (fun k => chartClassifierPullback (M := A) (E := F)
    (fun i => (a i).baseSet) hA k d) h).trans
    (chartClassifierPullback_preimage (TopCat.ofHom g) (fun i => (b i).baseSet) hB f d)

end Smoothability

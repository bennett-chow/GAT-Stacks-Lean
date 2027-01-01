import Mathlib.Topology.VectorBundle.Constructions

/-! # Additive topological structure on pulled-back vector-bundle fibers

These instances are inherited from the original fiber. They complete the
existing pullback module and topology instances for use in Hom bundles.
-/

open Bundle

namespace Bundle.Pullback

variable {B B' : Type*} {V : B → Type*} (f : B' → B)

instance addCommGroup [∀ x, AddCommGroup (V x)] (x : B') :
    AddCommGroup ((f *ᵖ V) x) :=
  inferInstanceAs (AddCommGroup (V (f x)))

instance isTopologicalAddGroup [∀ x, AddCommGroup (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] (x : B') :
    IsTopologicalAddGroup ((f *ᵖ V) x) :=
  inferInstanceAs (IsTopologicalAddGroup (V (f x)))

instance continuousSMul {𝕜 : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] (x : B') :
    ContinuousSMul 𝕜 ((f *ᵖ V) x) :=
  inferInstanceAs (ContinuousSMul 𝕜 (V (f x)))

end Bundle.Pullback

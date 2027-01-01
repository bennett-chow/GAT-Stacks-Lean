import Continuation.SignatureSmoothHomology.SimplexInjection

/-! Pushforward of the original smooth simplices along smooth maps. -/
noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial
namespace IndexTheory.DeRham.SmoothSimplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k m : ℕ}

section Pushforward

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The pushforward `f ∘ σ` of a smooth simplex along a smooth map `f : M → N`. -/
def pushforward (σ : SmoothSimplex I M k) (f : M → N) (hf : ContMDiff I J ∞ f) :
    SmoothSimplex J N k :=
  ⟨f ∘ σ.1, f ∘ σ.extension, σ.extensionDomain, σ.isOpen_extensionDomain,
    σ.stdSimplexAff_subset_extensionDomain, hf.comp_contMDiffOn σ.contMDiffOn_extension,
    fun x => congrArg f (σ.extension_apply x)⟩

theorem pushforward_apply (σ : SmoothSimplex I M k) (f : M → N) (hf : ContMDiff I J ∞ f)
    (x : stdSimplexAff k) : (σ.pushforward f hf).1 x = f (σ.1 x) :=
  rfl

theorem pushforward_comp (σ : SmoothSimplex I M k) (f : M → N) (hf : ContMDiff I J ∞ f)
    (A : (Fin m → ℝ) → (Fin k → ℝ)) (hA : ContDiff ℝ ∞ A)
    (hAΔ : Set.MapsTo A (stdSimplexAff m) (stdSimplexAff k)) :
    (σ.comp A hA hAΔ).pushforward f hf = (σ.pushforward f hf).comp A hA hAΔ :=
  rfl

theorem pushforward_face (σ : SmoothSimplex I M (k + 1)) (f : M → N) (hf : ContMDiff I J ∞ f)
    (i : Fin (k + 2)) : (σ.face i).pushforward f hf = (σ.pushforward f hf).face i :=
  rfl

theorem pushforward_id (σ : SmoothSimplex I M k) :
    σ.pushforward id contMDiff_id = σ :=
  rfl

end Pushforward

section Pushforward

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

theorem toContinuousSimplex_pushforward (σ : SmoothSimplex I M k)
    (f : M → N) (hf : ContMDiff I J ∞ f) :
    (σ.pushforward f hf).toContinuousSimplex =
      (⟨f, hf.continuous⟩ : C(M, N)).comp σ.toContinuousSimplex := rfl

end Pushforward

section SingularPushforward

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y]

theorem toSingularSimplex_pushforward (σ : SmoothSimplex I X k)
    (f : X → Y) (hf : ContMDiff I J ∞ f) :
    (σ.pushforward f hf).toSingularSimplex =
      (TopCat.toSSet.map (TopCat.ofHom (⟨f, hf.continuous⟩ : C(X, Y)))).app
        (Opposite.op ⦋k⦌) σ.toSingularSimplex := rfl

end SingularPushforward

end IndexTheory.DeRham.SmoothSimplex

import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.BundlePullbackComposition
open Bundle
variable {B B' B'' F : Type*} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)]
  (f : B' → B) (g : B'' → B')

/-- Native iterated pullback has the same topology as the native pullback
along the composite. No topology is replaced by a chosen trivialization. -/
def flatten (hg : Continuous g) :
    TotalSpace F (g *ᵖ (f *ᵖ E)) ≃ₜ TotalSpace F ((f ∘ g) *ᵖ E) where
  toFun z := ⟨z.proj,z.snd⟩
  invFun z := ⟨z.proj,z.snd⟩
  left_inv z := rfl
  right_inv z := rfl
  continuous_toFun := by
    apply (inducing_pullbackTotalSpaceEmbedding F E (f ∘ g)).continuous_iff.mpr
    exact (Pullback.continuous_proj F (f *ᵖ E) g).prodMk
      ((Pullback.continuous_lift F E f).comp (Pullback.continuous_lift F (f *ᵖ E) g))
  continuous_invFun := by
    apply (inducing_pullbackTotalSpaceEmbedding F (f *ᵖ E) g).continuous_iff.mpr
    apply (Pullback.continuous_proj F E (f ∘ g)).prodMk
    apply (inducing_pullbackTotalSpaceEmbedding F E f).continuous_iff.mpr
    exact (hg.comp (Pullback.continuous_proj F E (f ∘ g))).prodMk
      (Pullback.continuous_lift F E (f ∘ g))

omit [TopologicalSpace B] in
@[simp] theorem flatten_proj (hg : Continuous g) (z : TotalSpace F (g *ᵖ (f *ᵖ E))) :
    (flatten E f g hg z).proj=z.proj := rfl

/-- Equality of actual base maps gives equality of native pullback topologies. -/
def congr (f' : B' → B) (h : f=f') :
    TotalSpace F (f *ᵖ E) ≃ₜ TotalSpace F (f' *ᵖ E) := by
  subst f'
  exact Homeomorph.refl _

end IndexTheory.Index.BundlePullbackComposition
#lint- only unusedArguments simpNF synTaut

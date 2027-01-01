import IndexTheory.Index.BundlePullbackComposition
import IndexTheory.Index.BundleLinearHomeomorph
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.LinearPullbackComposition
open Bundle BundleLinearHomeomorph
variable {B B' B'' : Type*} [TopologicalSpace B'] [TopologicalSpace B'']
  (E : B → Type*) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace ℂ E)]
  (f : B' → B) (g : B'' → B')

/-- Flattening native pullbacks is the identity complex-linear map on fibers. -/
theorem flatten_linear (hg : Continuous g) :
    LinearOnFibers _ _ (BundlePullbackComposition.flatten E f g hg) := by
  intro b
  exact ⟨ContinuousLinearEquiv.refl ℂ _,fun _ => rfl⟩

/-- Congruence of actual base maps preserves the exact complex-linear fibers. -/
theorem congr_linear (f' : B' → B) (h : f=f') :
    LinearOnFibers _ _ (BundlePullbackComposition.congr E f f' h) := by
  subst f'
  intro b
  exact ⟨ContinuousLinearEquiv.refl ℂ _,fun _ => rfl⟩
end IndexTheory.Index.LinearPullbackComposition
#lint- only unusedArguments simpNF synTaut

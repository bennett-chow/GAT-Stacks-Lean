import IndexTheory.Index.BundleLinearHomeomorph

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.BundleLinearPullback
open Bundle BundleLinearHomeomorph
variable {B B' : Type*} [TopologicalSpace B']
  (E E' : B → Type*)
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℂ (E b)] [∀ b, TopologicalSpace (E b)]
  [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℂ (E' b)] [∀ b, TopologicalSpace (E' b)]
  [TopologicalSpace (TotalSpace ℂ E)] [TopologicalSpace (TotalSpace ℂ E')]
  (e : TotalSpace ℂ E ≃ₜ TotalSpace ℂ E') (he : LinearOnFibers E E' e) (f : B' → B)

/-- Pull back a genuine whole linear bundle homeomorphism along the SAME
base map. Both native pullback topologies and all original fibers are retained. -/
def homeomorph : TotalSpace ℂ (f *ᵖ E) ≃ₜ TotalSpace ℂ (f *ᵖ E') where
  toFun z := ⟨z.proj,(he (f z.proj)).choose z.snd⟩
  invFun z := ⟨z.proj,(he (f z.proj)).choose.symm z.snd⟩
  left_inv z := by
    rcases z with ⟨b,v⟩
    exact congrArg (TotalSpace.mk b) ((he (f b)).choose.symm_apply_apply v)
  right_inv z := by
    rcases z with ⟨b,v⟩
    exact congrArg (TotalSpace.mk b) ((he (f b)).choose.apply_symm_apply v)
  continuous_toFun := by
    apply (inducing_pullbackTotalSpaceEmbedding ℂ E' f).continuous_iff.mpr
    have hc := (Pullback.continuous_proj ℂ E f).prodMk
      (e.continuous.comp (Pullback.continuous_lift ℂ E f))
    convert hc using 1
    funext z
    exact Prod.ext rfl ((he (f z.proj)).choose_spec z.snd).symm
  continuous_invFun := by
    apply (inducing_pullbackTotalSpaceEmbedding ℂ E f).continuous_iff.mpr
    have hc := (Pullback.continuous_proj ℂ E' f).prodMk
      (e.symm.continuous.comp (Pullback.continuous_lift ℂ E' f))
    convert hc using 1
    funext z
    change (z.proj,(⟨f z.proj,(he (f z.proj)).choose.symm z.snd⟩ : TotalSpace ℂ E))=
      (z.proj,e.symm ⟨f z.proj,z.snd⟩)
    apply congrArg (fun v : TotalSpace ℂ E => (z.proj,v))
    apply e.injective
    rw [(he (f z.proj)).choose_spec,e.apply_symm_apply]
    exact congrArg (TotalSpace.mk (f z.proj)) ((he (f z.proj)).choose.apply_symm_apply z.snd)

/-- The native pullback homeomorphism uses exactly the given original
complex-linear fiber equivalences, including rank-zero and empty bases. -/
theorem linear : LinearOnFibers _ _ (homeomorph E E' e he f) := by
  intro b
  exact ⟨(he (f b)).choose,fun _ => rfl⟩

end IndexTheory.Index.BundleLinearPullback
#lint- only unusedArguments simpNF synTaut

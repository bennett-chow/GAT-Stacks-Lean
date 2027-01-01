import IndexTheory.Index.OrbitPhaseKernelEquiv

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RealHyperplaneModel
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Two genuine nonzero real functionals have one common transverse vector.
This is a finite algebraic choice, with no Hilbert or finite-dimensional premise. -/
theorem exists_common_transverse (L M : X →L[ℝ] ℝ) (hL : L≠0) (hM : M≠0) :
    ∃ w, L w≠0 ∧ M w≠0 := by
  have hx : ∃ x, L x≠0 := by
    by_contra! h
    exact hL (ContinuousLinearMap.ext h)
  have hy : ∃ y, M y≠0 := by
    by_contra! h
    exact hM (ContinuousLinearMap.ext h)
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  by_cases hmx : M x=0
  · by_cases hly : L y=0
    · refine ⟨x+y,?_,?_⟩
      · simpa only [map_add,hly,add_zero] using hx
      · simpa only [map_add,hmx,zero_add] using hy
    · exact ⟨y,hly,hy⟩
  · exact ⟨x,hx,hmx⟩

/-- The original bounded phase correction between the literal inherited
hyperplane carriers. No replacement norm or new finite-dimensional model. -/
def kernelMap (L M : X →L[ℝ] ℝ) (w : X) (hM : M w≠0) : L.ker →L[ℝ] M.ker :=
  ((OrbitPhaseKernelEquiv.phaseProjection M w).comp L.ker.subtypeL).codRestrict _
    (fun x => OrbitPhaseKernelEquiv.phaseProjection_phase M w x.val hM)

def kernelEquiv (L M : X →L[ℝ] ℝ) (w : X) (hL : L w≠0) (hM : M w≠0) :
    L.ker ≃L[ℝ] M.ker :=
  ContinuousLinearEquiv.equivOfInverse (kernelMap L M w hM) (kernelMap M L w hL)
    (fun x => Subtype.ext (OrbitPhaseKernelEquiv.phaseProjection_inverse L M w x.val hL x.property))
    (fun x => Subtype.ext (OrbitPhaseKernelEquiv.phaseProjection_inverse M L w x.val hM x.property))

theorem kernelEquiv_apply (L M : X →L[ℝ] ℝ) (w : X) (hL : L w≠0) (hM : M w≠0)
    (x : L.ker) : (kernelEquiv L M w hL hM x).val=x.val-(M x.val/M w) • w :=
  OrbitPhaseKernelEquiv.phaseProjection_apply M w x.val

/-- An actual bounded linear model identification for any two nonzero real
hyperplanes. Its continuity is in the original subspace norms. -/
def modelEquiv (L M : X →L[ℝ] ℝ) (hL : L≠0) (hM : M≠0) : L.ker ≃L[ℝ] M.ker :=
  kernelEquiv L M (Classical.choose (exists_common_transverse L M hL hM))
    (Classical.choose_spec (exists_common_transverse L M hL hM)).1
    (Classical.choose_spec (exists_common_transverse L M hL hM)).2

end IndexTheory.Index.RealHyperplaneModel
#lint- only unusedArguments simpNF synTaut

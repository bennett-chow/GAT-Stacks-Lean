import IndexTheory.Index.RegularPhaseSlice
import Mathlib.Tactic

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitPhaseKernelEquiv
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bounded linear correction along the genuine orbit direction to impose a
chosen real phase functional. The original norm remains unchanged. -/
def phaseProjection (L : X →L[ℝ] ℝ) (w : X) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X-((L w)⁻¹ • L).smulRight w

@[simp] theorem phaseProjection_apply (L : X →L[ℝ] ℝ) (w x : X) :
    phaseProjection L w x=x-(L x/L w) • w := by
  change x-((L w)⁻¹ * L x) • w=_
  rw [div_eq_mul_inv,mul_comm]

theorem phaseProjection_equation (A : X →L[ℝ] F) (L : X →L[ℝ] ℝ)
    (w x : X) (hAw : A w=0) : A (phaseProjection L w x)=A x := by
  simp only [phaseProjection_apply,map_sub,map_smul,hAw,smul_zero,sub_zero]

theorem phaseProjection_phase (L : X →L[ℝ] ℝ) (w x : X) (hLw : L w≠0) :
    L (phaseProjection L w x)=0 := by
  rw [phaseProjection_apply,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hLw,sub_self]

/-- Correcting back to the first transverse phase recovers the same original
vector, not merely its orbit or an abstract vector-space isomorphism. -/
theorem phaseProjection_inverse (L M : X →L[ℝ] ℝ) (w x : X)
    (hLw : L w≠0) (hLx : L x=0) :
    phaseProjection L w (phaseProjection M w x)=x := by
  have hratio : L (phaseProjection M w x)/L w= -(M x/M w) := by
    rw [phaseProjection_apply,map_sub,map_smul,smul_eq_mul,hLx,zero_sub]
    field_simp
  rw [phaseProjection_apply,hratio,neg_smul,sub_neg_eq_add,phaseProjection_apply]
  abel

/-- The correction is a bounded linear map between the two literal joint
kernels, with their inherited subspace norms. -/
def kernelMap (A : X →L[ℝ] F) (L M : X →L[ℝ] ℝ) (w : X)
    (hAw : A w=0) (hMw : M w≠0) : (A.prod L).ker →L[ℝ] (A.prod M).ker :=
  ((phaseProjection M w).comp (A.prod L).ker.subtypeL).codRestrict _ (by
    intro x
    apply Prod.ext
    · exact (phaseProjection_equation A M w x.val hAw).trans (congrArg Prod.fst x.property)
    · exact phaseProjection_phase M w x.val hMw)

/-- Different actual transverse phase choices have continuously linearly
isomorphic literal kernels. This is not asserted to be a norm isometry. -/
def kernelEquiv (A : X →L[ℝ] F) (L M : X →L[ℝ] ℝ) (w : X)
    (hAw : A w=0) (hLw : L w≠0) (hMw : M w≠0) :
    (A.prod L).ker ≃L[ℝ] (A.prod M).ker :=
  ContinuousLinearEquiv.equivOfInverse (kernelMap A L M w hAw hMw)
    (kernelMap A M L w hAw hLw)
    (fun x => Subtype.ext (phaseProjection_inverse L M w x.val hLw (congrArg Prod.snd x.property)))
    (fun x => Subtype.ext (phaseProjection_inverse M L w x.val hMw (congrArg Prod.snd x.property)))

theorem kernelEquiv_apply (A : X →L[ℝ] F) (L M : X →L[ℝ] ℝ) (w : X)
    (hAw : A w=0) (hLw : L w≠0) (hMw : M w≠0) (x : (A.prod L).ker) :
    (kernelEquiv A L M w hAw hLw hMw x).val=x.val-(M x.val/M w) • w :=
  phaseProjection_apply M w x.val

/-- The finrank equality is an exact consequence of the actual bounded linear
kernel equivalence, independent of a separately assigned numerical dimension. -/
theorem kernel_finrank_eq (A : X →L[ℝ] F) (L M : X →L[ℝ] ℝ) (w : X)
    (hAw : A w=0) (hLw : L w≠0) (hMw : M w≠0) :
    Module.finrank ℝ (A.prod L).ker=Module.finrank ℝ (A.prod M).ker :=
  (kernelEquiv A L M w hAw hLw hMw).toLinearEquiv.finrank_eq

/-- Finite-dimensionality is equivalent for both genuine transverse phases. -/
theorem finite_kernel_iff (A : X →L[ℝ] F) (L M : X →L[ℝ] ℝ) (w : X)
    (hAw : A w=0) (hLw : L w≠0) (hMw : M w≠0) :
    FiniteDimensional ℝ (A.prod L).ker ↔ FiniteDimensional ℝ (A.prod M).ker := by
  let e := kernelEquiv A L M w hAw hLw hMw
  constructor
  · intro h
    let := h
    exact FiniteDimensional.of_injective e.symm.toLinearEquiv.toLinearMap e.symm.injective
  · intro h
    let := h
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective

/-- Finite dimension and the exact integer dimension identity transfer from
the original physical phase to any other actual transverse phase. -/
theorem finite_dimension_transfer (A : X →L[ℝ] F) (L M : X →L[ℝ] ℝ) (w : X)
    (hAw : A w=0) (hLw : L w≠0) (hMw : M w≠0)
    [FiniteDimensional ℝ (A.prod L).ker] (k : ℤ)
    (hk : (Module.finrank ℝ (A.prod L).ker : ℤ)=2*k-1) :
    FiniteDimensional ℝ (A.prod M).ker ∧
      (Module.finrank ℝ (A.prod M).ker : ℤ)=2*k-1 := by
  let e := kernelEquiv A L M w hAw hLw hMw
  refine ⟨FiniteDimensional.of_injective e.symm.toLinearEquiv.toLinearMap e.symm.injective,?_⟩
  rw [← e.toLinearEquiv.finrank_eq]
  exact hk

end IndexTheory.Index.OrbitPhaseKernelEquiv
#lint- only unusedArguments simpNF synTaut

import IndexTheory.Index.FiniteCokernelSurjectivity
import IndexTheory.Index.SplitKernelFamily
import Mathlib.Tactic.Linter

/-! Finite-cokernel stabilization of the genuine operator.  The finite
summand is the actual cokernel complement from a Fredholm package; the
augmented operator, bounded right inverse and kernel identification are
constructed, including when the original operator is not surjective. -/
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.FredholmStabilization
open Set Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {D : E →L[ℝ] F} (p : D.FredholmPackage)

def complementProjection : F →L[ℝ] p.decCodom.X₀ :=
  p.decCodom.X₀.projectionOntoL p.decCodom.X₁ p.decCodom.isTopCompl.symm

def augmented (T : E →L[ℝ] F) : E × p.decCodom.X₀ →L[ℝ] F :=
  T.coprod p.decCodom.X₀.subtypeL

theorem augmented_apply (T : E →L[ℝ] F) (x : E × p.decCodom.X₀) :
    augmented p T x = T x.1 + x.2 := rfl

def rightInverse : F →L[ℝ] E × p.decCodom.X₀ :=
  p.quasiInverse.prod (complementProjection p)

theorem apply_quasiInverse (y : F) : D (p.quasiInverse y) = p.decCodom.proj y := by
  have h := congrArg (fun A : E →L[ℝ] F => A (p.quasiInverse y)) p.eq_equiv
  rw [h]
  simp [ContinuousLinearMap.FredholmPackage.quasiInverse]

theorem complementProjection_operator (x : E) : complementProjection p (D x) = 0 := by
  rw [congrArg (fun A : E →L[ℝ] F => A x) p.eq_equiv]
  change p.decCodom.X₀.projectionOntoL p.decCodom.X₁ p.decCodom.isTopCompl.symm
    (p.equiv (p.decDom.proj x) : F) = 0
  exact Submodule.projectionOntoL_apply_right p.decCodom.isTopCompl.symm _

theorem comp_rightInverse :
    (augmented p D).comp (rightInverse p) = ContinuousLinearMap.id ℝ F := by
  ext y
  change D (p.quasiInverse y) + (complementProjection p y : F) = y
  rw [apply_quasiInverse]
  simpa only [Submodule.prodEquivOfIsTopCompl_apply, Submodule.prodEquivOfIsTopCompl_symm_apply, complementProjection, FredholmDecomposition.proj] using
    (p.decCodom.X₁.prodEquivOfIsTopCompl p.decCodom.X₀ p.decCodom.isTopCompl).apply_symm_apply y

/-- At the center no spurious kernel direction is introduced by stabilization. -/
theorem augmented_kernel_iff (x : E × p.decCodom.X₀) :
    augmented p D x = 0 ↔ D x.1 = 0 ∧ x.2 = 0 := by
  constructor
  · intro h
    have hc := congrArg (complementProjection p) h
    change complementProjection p (D x.1 + (x.2 : F)) = complementProjection p 0 at hc
    rw [map_add, complementProjection_operator, map_zero, zero_add] at hc
    have hx : x.2 = 0 := by simpa [complementProjection] using hc
    refine ⟨?_,hx⟩
    simpa [augmented_apply,hx] using h
  · rintro ⟨hD,hc⟩
    rw [augmented_apply,hD,hc]
    simp

/-- The original kernel with its literal inherited topology is the entire
kernel of the stabilized operator at the reference point. -/
def kernelEquiv : D.ker ≃L[ℝ] (augmented p D).ker :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.inl ℝ E p.decCodom.X₀).comp D.ker.subtypeL |>.codRestrict
      (augmented p D).ker (fun v => (augmented_kernel_iff p _).mpr ⟨v.property,rfl⟩))
    ((ContinuousLinearMap.fst ℝ E p.decCodom.X₀).comp (augmented p D).ker.subtypeL |>.codRestrict
      D.ker (fun x => ((augmented_kernel_iff p _).mp x.property).1))
    (fun _ => rfl)
    (fun x => Subtype.ext (Prod.ext rfl ((augmented_kernel_iff p _).mp x.property).2.symm))

theorem finiteDimensional_kernel : FiniteDimensional ℝ (augmented p D).ker := by
  let : FiniteDimensional ℝ D.ker := p.ker_eq.symm ▸ p.decDom.finite_X₀
  exact (kernelEquiv p).toLinearEquiv.finiteDimensional

/-- Stabilization varies in the original operator-norm topology. -/
theorem continuous_augmented : Continuous (augmented p) := by
  have he : augmented p = fun T => T.comp (ContinuousLinearMap.fst ℝ E p.decCodom.X₀) +
      p.decCodom.X₀.subtypeL.comp (ContinuousLinearMap.snd ℝ E p.decCodom.X₀) := rfl
  rw [he]
  fun_prop

def regularDomain : Set (E →L[ℝ] F) :=
  augmented p ⁻¹' SplitKernelFamily.domain (augmented p D) (rightInverse p) (comp_rightInverse p)

theorem center_mem_regularDomain : D ∈ regularDomain p :=
  SplitKernelFamily.center_mem_domain _ _ _

theorem isOpen_regularDomain [CompleteSpace E] : IsOpen (regularDomain p) := by
  let : FiniteDimensional ℝ p.decCodom.X₀ := p.decCodom.finite_X₀
  let : CompleteSpace p.decCodom.X₀ := FiniteDimensional.complete ℝ _
  exact (SplitKernelFamily.isOpen_domain _ _ _).preimage (continuous_augmented p)

def nearbyRightInverse (T : E →L[ℝ] F) : F →L[ℝ] E × p.decCodom.X₀ :=
  SplitKernelFamily.rightInverse (augmented p D) (rightInverse p) (comp_rightInverse p) (augmented p T)

theorem comp_nearbyRightInverse {T : E →L[ℝ] F} (hT : T ∈ regularDomain p) :
    (augmented p T).comp (nearbyRightInverse p T) = ContinuousLinearMap.id ℝ F :=
  SplitKernelFamily.comp_rightInverse _ _ _ hT

def nearbyKernelEquiv {T : E →L[ℝ] F} (hT : T ∈ regularDomain p) :
    D.ker ≃L[ℝ] (augmented p T).ker :=
  (kernelEquiv p).trans (SplitKernelFamily.kernelEquiv _ _ _ hT)

theorem finiteDimensional_nearbyKernel {T : E →L[ℝ] F} (hT : T ∈ regularDomain p) :
    FiniteDimensional ℝ (augmented p T).ker := by
  let : FiniteDimensional ℝ D.ker := p.isFredholm.finite_ker
  exact (nearbyKernelEquiv p hT).toLinearEquiv.finiteDimensional

theorem continuousOn_nearbyRightInverse [CompleteSpace E] :
    ContinuousOn (nearbyRightInverse p) (regularDomain p) := by
  let : FiniteDimensional ℝ p.decCodom.X₀ := p.decCodom.finite_X₀
  let : CompleteSpace p.decCodom.X₀ := FiniteDimensional.complete ℝ _
  exact (SplitKernelFamily.continuousOn_rightInverse _ _ _).comp
    (continuous_augmented p).continuousOn (fun _ hT => hT)

end IndexTheory.Index.FredholmStabilization
#lint- only unusedArguments simpNF synTaut

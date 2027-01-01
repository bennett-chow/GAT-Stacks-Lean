import IndexTheory.Index.PhysicalSliceQuotientAtlas
import IndexTheory.Index.RegularPhaseSlice

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PhysicalOpenPhaseDomain
open Set Topology RegularPhaseSlice CirclePhaseSlice PhysicalPhaseTrivialization
open scoped ContDiff
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- Actual original configurations reconstructed from physical phase coordinates. -/
def realization (u : E) (l : E →L[ℂ] ℂ) (x : (phaseFunctional (A := P) l).ker) : P × E :=
  (x.val.1,x.val.2-u)

theorem realization_contDiff (u : E) (l : E →L[ℂ] ℂ) :
    ContDiff ℝ ∞ (realization (P := P) u l) := by
  have h : ContDiff ℝ ∞ (fun x : (phaseFunctional (A := P) l).ker => x.val) :=
    (phaseFunctional (A := P) l).ker.subtypeL.contDiff
  exact h.fst.prodMk (h.snd.sub contDiff_const)

/-- The genuine positive phase domain inside the original real hyperplane. -/
def domain (S : Set (P × E)) (u : E) (l : E →L[ℂ] ℂ) :
    Set (phaseFunctional (A := P) l).ker :=
  {x | realization u l x ∈ S ∧ 0 < (l x.val.2).re}

theorem isOpen_domain (S : Set (P × E)) (hS : IsOpen S) (u : E) (l : E →L[ℂ] ℂ) :
    IsOpen (domain S u l) :=
  (hS.preimage (realization_contDiff u l).continuous).inter
    (isOpen_lt continuous_const
      (show Continuous (fun x : (phaseFunctional (A := P) l).ker => (l x.val.2).re) by fun_prop))

/-- Physical coordinates identify this open hyperplane domain with the literal
positive slice inside the original subset. Both topologies are inherited. -/
def sliceHomeomorph (S : Set (P × E)) (u : E) (l : E →L[ℂ] ℂ) :
    domain S u l ≃ₜ PositiveSlice S u l where
  toFun x := ⟨⟨realization u l x.val,x.property.1⟩,by
    change (l (u+(x.val.val.2-u))).im=0 ∧ 0<(l (u+(x.val.val.2-u))).re
    have h : u+(x.val.val.2-u)=x.val.val.2 := by abel
    rw [h]
    exact ⟨x.val.property,x.property.2⟩⟩
  invFun x := ⟨⟨(x.val.val.1,u+x.val.val.2),x.property.1⟩,by
    refine ⟨?_,x.property.2⟩
    change (x.val.val.1,(u+x.val.val.2)-u)∈S
    simpa only [add_sub_cancel_left] using x.val.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change u+(x.val.val.2-u)=x.val.val.2
      abel
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (u+x.val.val.2)-u=x.val.val.2
      abel
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (realization_contDiff u l).continuous.comp continuous_subtype_val
  continuous_invFun := by fun_prop

theorem sliceHomeomorph_original (S : Set (P × E)) (u : E) (l : E →L[ℂ] ℂ)
    (x : domain S u l) : (sliceHomeomorph S u l x).val.val=realization u l x.val := rfl

end IndexTheory.Index.PhysicalOpenPhaseDomain
#lint- only unusedArguments simpNF synTaut

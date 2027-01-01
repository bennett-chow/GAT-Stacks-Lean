import IndexTheory.Index.ComplexRightInverse
import IndexTheory.Index.ComplexReferenceOrientation
import Mathlib.Tactic.Linter
/-! Actual COMPLEX local kernel frames on the original max-norm carriers.
Only genuinely complex operators and genuinely complex right inverses enter.
This supplies complex reference chart compatibility, not an orientation of
real SW curvature kernels. -/
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ComplexKernelFrames
open Set Topology
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
/-- Projection onto the actual derivative kernel using a bounded right inverse. -/
def kernelProjection (D : E →L[ℂ] F) (R : F →L[ℂ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℂ F) : E →L[ℂ] D.ker :=
  (ContinuousLinearMap.id ℂ E - R.comp D).codRestrict D.ker (by
    intro x
    change D (x - R (D x)) = 0
    rw [map_sub, show D (R (D x)) = D x from congrArg (fun L : F →L[ℂ] F => L (D x)) hR,
      sub_self])

@[simp] theorem kernelProjection_coe (D : E →L[ℂ] F) (R : F →L[ℂ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℂ F) (x : E) :
    (kernelProjection D R hR x : E) = x - R (D x) := rfl

@[simp] theorem kernelProjection_apply_ker (D : E →L[ℂ] F) (R : F →L[ℂ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℂ F) (v : D.ker) :
    kernelProjection D R hR v = v := by
  apply Subtype.ext
  simp

/-- Actual linear coordinates and their bounded inverse. -/
def splitEquiv (D : E →L[ℂ] F) (R : F →L[ℂ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℂ F) : E ≃L[ℂ] D.ker × F :=
  ContinuousLinearEquiv.equivOfInverse ((kernelProjection D R hR).prod D)
    (D.ker.subtypeL.coprod R)
    (by
      intro x
      change (x - R (D x)) + R (D x) = x
      exact sub_add_cancel _ _)
    (by
      rintro ⟨v, y⟩
      have hy : D (R y) = y := congrArg (fun L : F →L[ℂ] F => L y) hR
      have hv : D v = 0 := v.property
      apply Prod.ext
      · apply Subtype.ext
        change ((v : E) + R y) - R (D ((v : E) + R y)) = v
        rw [map_add, hv, zero_add, hy, add_sub_cancel_right]
      · change D ((v : E) + R y) = y
        rw [map_add, hv, zero_add, hy])

@[simp] theorem splitEquiv_apply (D : E →L[ℂ] F) (R : F →L[ℂ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℂ F) (x : E) :
    splitEquiv D R hR x = (kernelProjection D R hR x, D x) := rfl

@[simp] theorem splitEquiv_symm_apply (D : E →L[ℂ] F) (R : F →L[ℂ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℂ F) (v : D.ker) (y : F) :
    (splitEquiv D R hR).symm (v, y) = (v : E) + R y := rfl

variable (D : E →L[ℂ] F) (R : F →L[ℂ] E)
  (hR : D.comp R = ContinuousLinearMap.id ℂ F)
def coordinates (T : E →L[ℂ] F) : E →L[ℂ] D.ker × F :=
  (kernelProjection D R hR).prod T

def domain : Set (E →L[ℂ] F) := {T | (coordinates D R hR T).IsInvertible}

theorem coordinates_center : coordinates D R hR D =
    (splitEquiv D R hR).toContinuousLinearMap := rfl

theorem center_mem_domain : D ∈ domain D R hR := by
  rw [domain, mem_ofPred_eq, coordinates_center]
  exact ContinuousLinearMap.isInvertible_equiv

theorem continuous_coordinates : Continuous (coordinates D R hR) := by
  unfold coordinates
  exact (ContinuousLinearMap.prodₗᵢ ℂ).continuous.comp (continuous_const.prodMk continuous_id)

theorem isOpen_domain [CompleteSpace E] : IsOpen (domain D R hR) := by
  apply isOpen_iff_mem_nhds.mpr
  intro T hT
  exact (continuous_coordinates D R hR).continuousAt.preimage_mem_nhds hT.eventually_nhds

/-- The ambient-valued kernel frame is defined using the actual inverse of
one fixed-projection/variable-operator coordinate map. -/
def frame (T : E →L[ℂ] F) : D.ker →L[ℂ] E :=
  (coordinates D R hR T).inverse.comp (ContinuousLinearMap.inl ℂ D.ker F)

def rightInverse (T : E →L[ℂ] F) : F →L[ℂ] E :=
  (coordinates D R hR T).inverse.comp (ContinuousLinearMap.inr ℂ D.ker F)

theorem coordinates_frame {T : E →L[ℂ] F} (hT : T ∈ domain D R hR) (v : D.ker) :
    coordinates D R hR T (frame D R hR T v) = (v,0) :=
  hT.self_apply_inverse (v,0)

theorem frame_kernel {T : E →L[ℂ] F} (hT : T ∈ domain D R hR) (v : D.ker) :
    T (frame D R hR T v) = 0 :=
  congrArg Prod.snd (coordinates_frame D R hR hT v)

theorem projection_frame {T : E →L[ℂ] F} (hT : T ∈ domain D R hR) (v : D.ker) :
    kernelProjection D R hR (frame D R hR T v) = v :=
  congrArg Prod.fst (coordinates_frame D R hR hT v)

theorem frame_projection {T : E →L[ℂ] F} (hT : T ∈ domain D R hR) (x : T.ker) :
    frame D R hR T (kernelProjection D R hR x) = x := by
  apply hT.injective
  rw [coordinates_frame D R hR hT]
  apply Prod.ext
  · rfl
  · exact x.property.symm

theorem comp_rightInverse {T : E →L[ℂ] F} (hT : T ∈ domain D R hR) :
    T.comp (rightInverse D R hR T) = ContinuousLinearMap.id ℂ F := by
  ext y
  exact congrArg Prod.snd (hT.self_apply_inverse (0,y))

/-- A bounded equivalence onto the actual varying kernel, not an abstract
space with the same dimension. -/
def kernelEquiv {T : E →L[ℂ] F} (hT : T ∈ domain D R hR) : D.ker ≃L[ℂ] T.ker :=
  ContinuousLinearEquiv.equivOfInverse
    ((frame D R hR T).codRestrict T.ker (frame_kernel D R hR hT))
    ((kernelProjection D R hR).comp T.ker.subtypeL)
    (projection_frame D R hR hT)
    (fun x => Subtype.ext (frame_projection D R hR hT x))

theorem continuousOn_frame [CompleteSpace E] :
    ContinuousOn (frame D R hR) (domain D R hR) := by
  intro T hT
  have hi := (hT.contDiffAt_map_inverse (n := ∞)).continuousAt.comp
    (continuous_coordinates D R hR).continuousAt
  exact (hi.clm_comp continuousAt_const).continuousWithinAt

theorem continuousOn_rightInverse [CompleteSpace E] :
    ContinuousOn (rightInverse D R hR) (domain D R hR) := by
  intro T hT
  have hi := (hT.contDiffAt_map_inverse (n := ∞)).continuousAt.comp
    (continuous_coordinates D R hR).continuousAt
  exact (hi.clm_comp continuousAt_const).continuousWithinAt

/-- The local total space retains each actual equation `T x = 0`. -/
abbrev Total := {tx : (E →L[ℂ] F) × E // tx.1 ∈ domain D R hR ∧ tx.1 tx.2 = 0}

/-- A genuine homeomorphism trivializing the entire local kernel total space. -/
def totalHomeomorph [CompleteSpace E] :
    Total D R hR ≃ₜ (domain D R hR) × D.ker where
  toFun tx := (⟨tx.val.1, tx.property.1⟩,
    kernelProjection D R hR tx.val.2)
  invFun tv := ⟨(tv.1.val, frame D R hR tv.1.val tv.2),
    tv.1.property, frame_kernel D R hR tv.1.property tv.2⟩
  left_inv tx := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact frame_projection D R hR tx.property.1 ⟨tx.val.2,tx.property.2⟩
  right_inv tv := by
    apply Prod.ext
    · rfl
    · exact projection_frame D R hR tv.1.property tv.2
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((kernelProjection D R hR).continuous.comp
        (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := by
    have hf : Continuous (fun tv : (domain D R hR) × D.ker =>
        frame D R hR tv.1.val) :=
      (continuousOn_frame D R hR).domRestrict.comp continuous_fst
    exact ((continuous_subtype_val.comp continuous_fst).prodMk
      (hf.clm_apply continuous_snd)).subtype_mk _

theorem totalHomeomorph_base [CompleteSpace E] (tx : Total D R hR) :
    ((totalHomeomorph D R hR tx).1 : E →L[ℂ] F) = tx.val.1 := rfl

theorem frame_center (v : D.ker) : frame D R hR D v = v := by
  simpa only [kernelProjection_apply_ker] using
    frame_projection D R hR (center_mem_domain D R hR) v


section Transitions
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable (D₂ : E →L[ℂ] F) (R₂ : F →L[ℂ] E)
  (hR₂ : D₂.comp R₂ = ContinuousLinearMap.id ℂ F)
  (e : V ≃L[ℂ] D.ker) (e₂ : V ≃L[ℂ] D₂.ker)
  {T : E →L[ℂ] F} (hT : T ∈ domain D R hR) (hT₂ : T ∈ domain D₂ R₂ hR₂)
/-- The coordinate change uses the SAME actual T-kernel in the middle. -/
def transition : V ≃L[ℂ] V :=
  ((e.trans (kernelEquiv D R hR hT)).trans
    (kernelEquiv D₂ R₂ hR₂ hT₂).symm).trans e₂.symm
/-- Complex reference transitions preserve real determinant sign. -/
theorem transition_det_pos :
    0 < (((transition D R hR D₂ R₂ hR₂ e e₂ hT hT₂).toLinearEquiv.restrictScalars ℝ).toLinearMap).det :=
  ComplexReferenceOrientation.det_realification_pos _
/-- Actual complex reference charts have compatible real orientations. -/
theorem transition_orientation [FiniteDimensional ℂ V] :
    Orientation.map (Fin (Module.finrank ℂ V) × Fin 2)
      ((transition D R hR D₂ R₂ hR₂ e e₂ hT hT₂).toLinearEquiv.restrictScalars ℝ)
      (ComplexReferenceOrientation.orientation (E := V)) =
        ComplexReferenceOrientation.orientation (E := V) :=
  ComplexReferenceOrientation.orientation_preserved _
end Transitions
section ActualAffineFamily
variable {EC FC B : Type*} [NormedAddCommGroup EC] [NormedSpace ℂ EC]
  [NormedAddCommGroup FC] [NormedSpace ℂ FC]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
/-- Construct genuine complex reference frames for an actual compact affine
Fredholm family. The neighborhood is open in the ORIGINAL coefficient space;
no compactness of a Banach neighborhood is assumed. -/
theorem exists_of_complex_affine_family
    (V : B →L[ℝ] (EC →L[ℂ] FC)) (D₀ : EC →L[ℂ] FC) (A : B → EC →L[ℂ] FC)
    (hA : ∀ b, A b = D₀ + V b) (hf : ∀ b, (A b).IsFredholm)
    (hE : CompleteSpace EC) (K : Set B) (hK : IsCompact K) :
    ∃ U : Submodule ℂ FC, FiniteDimensional ℂ U ∧
      ∀ b ∈ K, ∃ R : FC →L[ℂ] EC × U,
        ∃ hR : (FiniteComplexStabilizer.complexAugmented U (A b)).comp R =
          ContinuousLinearMap.id ℂ FC,
        let D := FiniteComplexStabilizer.complexAugmented U (A b)
        let O := {x : B | FiniteComplexStabilizer.complexAugmented U (A x) ∈ domain D R hR}
        IsOpen O ∧ b ∈ O ∧ FiniteDimensional ℂ D.ker ∧
        ContinuousOn (fun x => frame D R hR (FiniteComplexStabilizer.complexAugmented U (A x))) O ∧
        (∀ x ∈ O, Nonempty (D.ker ≃L[ℂ] (FiniteComplexStabilizer.complexAugmented U (A x)).ker)) ∧
        (∀ v : D.ker, frame D R hR D v = v) := by
  let : CompleteSpace EC := hE
  obtain ⟨U,hU,hall⟩ := ComplexRightInverse.exists_of_complex_affine_family V D₀ A hA hf hE K hK
  let : FiniteDimensional ℂ U := hU
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  have hcont : Continuous A := by
    have he : A = fun b => D₀ + V b := funext hA
    rw [he]
    exact continuous_const.add V.continuous
  have haug : Continuous (fun b => FiniteComplexStabilizer.complexAugmented U (A b)) := by
    change Continuous (fun b => (A b).coprod U.subtypeL)
    have he : (fun b => (A b).coprod U.subtypeL) =
        fun b => (A b).comp (ContinuousLinearMap.fst ℂ EC U) +
          U.subtypeL.comp (ContinuousLinearMap.snd ℂ EC U) := by
      funext b
      apply ContinuousLinearMap.ext
      intro z
      rfl
    rw [he]
    exact (hcont.clm_comp continuous_const).add continuous_const
  refine ⟨U,hU,?_⟩
  intro b hb
  obtain ⟨⟨R,hR,_⟩,hfin,_⟩ := hall b hb
  refine ⟨R,hR,?_,?_,hfin,?_,?_,?_⟩
  · exact (isOpen_domain _ _ _).preimage haug
  · exact center_mem_domain _ _ _
  · exact (continuousOn_frame _ _ _).comp haug.continuousOn (fun _ h => h)
  · intro x hx
    exact ⟨kernelEquiv _ _ _ hx⟩
  · exact frame_center _ _ _
end ActualAffineFamily

end IndexTheory.Index.ComplexKernelFrames
#lint- only unusedArguments simpNF synTaut

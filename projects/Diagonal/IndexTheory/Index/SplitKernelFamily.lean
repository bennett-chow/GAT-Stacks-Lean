import IndexTheory.Index.SplitSubmersionLevelSet
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linter

/-! Actual local kernel coordinates for a split operator family.  The kernel
at the center is fixed, while every nearby kernel is the literal kernel of
its own operator.  These charts are suitable after finite-cokernel stabilization;
no continuity of unstabilized kernels through a rank jump is assumed. -/
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.SplitKernelFamily
open Set Topology
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (D : E →L[ℝ] F) (R : F →L[ℝ] E)
  (hR : D.comp R = ContinuousLinearMap.id ℝ F)

def coordinates (T : E →L[ℝ] F) : E →L[ℝ] D.ker × F :=
  (SplitSubmersionLevelSet.kernelProjection D R hR).prod T

def domain : Set (E →L[ℝ] F) := {T | (coordinates D R hR T).IsInvertible}

theorem coordinates_center : coordinates D R hR D =
    (SplitSubmersionLevelSet.splitEquiv D R hR).toContinuousLinearMap := rfl

theorem center_mem_domain : D ∈ domain D R hR := by
  rw [domain, mem_ofPred_eq, coordinates_center]
  exact ContinuousLinearMap.isInvertible_equiv

theorem continuous_coordinates : Continuous (coordinates D R hR) := by
  unfold coordinates
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_const.prodMk continuous_id)

theorem isOpen_domain [CompleteSpace E] : IsOpen (domain D R hR) := by
  apply isOpen_iff_mem_nhds.mpr
  intro T hT
  exact (continuous_coordinates D R hR).continuousAt.preimage_mem_nhds hT.eventually_nhds

/-- The ambient-valued kernel frame is defined using the actual inverse of
one fixed-projection/variable-operator coordinate map. -/
def frame (T : E →L[ℝ] F) : D.ker →L[ℝ] E :=
  (coordinates D R hR T).inverse.comp (ContinuousLinearMap.inl ℝ D.ker F)

def rightInverse (T : E →L[ℝ] F) : F →L[ℝ] E :=
  (coordinates D R hR T).inverse.comp (ContinuousLinearMap.inr ℝ D.ker F)

theorem coordinates_frame {T : E →L[ℝ] F} (hT : T ∈ domain D R hR) (v : D.ker) :
    coordinates D R hR T (frame D R hR T v) = (v,0) :=
  hT.self_apply_inverse (v,0)

theorem frame_kernel {T : E →L[ℝ] F} (hT : T ∈ domain D R hR) (v : D.ker) :
    T (frame D R hR T v) = 0 :=
  congrArg Prod.snd (coordinates_frame D R hR hT v)

theorem projection_frame {T : E →L[ℝ] F} (hT : T ∈ domain D R hR) (v : D.ker) :
    SplitSubmersionLevelSet.kernelProjection D R hR (frame D R hR T v) = v :=
  congrArg Prod.fst (coordinates_frame D R hR hT v)

theorem frame_projection {T : E →L[ℝ] F} (hT : T ∈ domain D R hR) (x : T.ker) :
    frame D R hR T (SplitSubmersionLevelSet.kernelProjection D R hR x) = x := by
  apply hT.injective
  rw [coordinates_frame D R hR hT]
  apply Prod.ext
  · rfl
  · exact x.property.symm

theorem comp_rightInverse {T : E →L[ℝ] F} (hT : T ∈ domain D R hR) :
    T.comp (rightInverse D R hR T) = ContinuousLinearMap.id ℝ F := by
  ext y
  exact congrArg Prod.snd (hT.self_apply_inverse (0,y))

/-- A bounded equivalence onto the actual varying kernel, not an abstract
space with the same dimension. -/
def kernelEquiv {T : E →L[ℝ] F} (hT : T ∈ domain D R hR) : D.ker ≃L[ℝ] T.ker :=
  ContinuousLinearEquiv.equivOfInverse
    ((frame D R hR T).codRestrict T.ker (frame_kernel D R hR hT))
    ((SplitSubmersionLevelSet.kernelProjection D R hR).comp T.ker.subtypeL)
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
abbrev Total := {tx : (E →L[ℝ] F) × E // tx.1 ∈ domain D R hR ∧ tx.1 tx.2 = 0}

/-- A genuine homeomorphism trivializing the entire local kernel total space. -/
def totalHomeomorph [CompleteSpace E] :
    Total D R hR ≃ₜ (domain D R hR) × D.ker where
  toFun tx := (⟨tx.val.1, tx.property.1⟩,
    SplitSubmersionLevelSet.kernelProjection D R hR tx.val.2)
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
      ((SplitSubmersionLevelSet.kernelProjection D R hR).continuous.comp
        (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := by
    have hf : Continuous (fun tv : (domain D R hR) × D.ker =>
        frame D R hR tv.1.val) :=
      (continuousOn_frame D R hR).domRestrict.comp continuous_fst
    exact ((continuous_subtype_val.comp continuous_fst).prodMk
      (hf.clm_apply continuous_snd)).subtype_mk _

theorem totalHomeomorph_base [CompleteSpace E] (tx : Total D R hR) :
    ((totalHomeomorph D R hR tx).1 : E →L[ℝ] F) = tx.val.1 := rfl

theorem frame_center (v : D.ker) : frame D R hR D v = v := by
  simpa only [SplitSubmersionLevelSet.kernelProjection_apply_ker] using
    frame_projection D R hR (center_mem_domain D R hR) v

end IndexTheory.Index.SplitKernelFamily
#lint- only unusedArguments simpNF synTaut

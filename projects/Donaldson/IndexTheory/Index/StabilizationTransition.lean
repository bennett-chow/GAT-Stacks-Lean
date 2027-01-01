import IndexTheory.Index.SplitKernelFamily
import Mathlib.Tactic.Linter

/-! Actual transition maps under finite stabilization enlargement.
All maps act on literal original kernels and original maxnorm products.
The construction is linear over the given normed field, so a genuinely
complex-linear reference admits the same complex-linear transition. -/
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.StabilizationTransition
open Set Topology
variable {𝕜 E F V : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
variable (A : E →L[𝕜] F) (R : F →L[𝕜] E)
  (hR : A.comp R = ContinuousLinearMap.id 𝕜 F) (J : V →L[𝕜] F)

include hR in
theorem apply_rightInverse (y : F) : A (R y) = y :=
  congrArg (fun T : F →L[𝕜] F => T y) hR

/-- Adding the actual parameter map J splits the enlarged kernel by an
explicit bounded linear map. No finite-dimensional or orientation premise
is needed to construct the transition. -/
def forwardMap : (A.coprod J).ker →L[𝕜] A.ker × V :=
  ((((ContinuousLinearMap.fst 𝕜 E V) +
      (R.comp J).comp (ContinuousLinearMap.snd 𝕜 E V)).comp (A.coprod J).ker.subtypeL).codRestrict
    A.ker (by
      intro z
      change A (z.val.1 + R (J z.val.2)) = 0
      rw [map_add,apply_rightInverse A R hR]
      exact z.property)).prod
    ((ContinuousLinearMap.snd 𝕜 E V).comp (A.coprod J).ker.subtypeL)

def inverseMap : A.ker × V →L[𝕜] (A.coprod J).ker :=
  (((A.ker.subtypeL.comp (ContinuousLinearMap.fst 𝕜 A.ker V)) -
      (R.comp J).comp (ContinuousLinearMap.snd 𝕜 A.ker V)).prod
    (ContinuousLinearMap.snd 𝕜 A.ker V)).codRestrict (A.coprod J).ker (by
      intro kv
      change A (kv.1.val - R (J kv.2)) + J kv.2 = 0
      rw [map_sub,apply_rightInverse A R hR]
      have hk : A kv.1.val = 0 := kv.1.property
      rw [hk,zero_sub,neg_add_cancel])

/-- The explicit stabilization transition is an actual bounded linear
isomorphism of the literal enlarged kernel with the old kernel times V. -/
def kernelEquiv : (A.coprod J).ker ≃L[𝕜] A.ker × V :=
  ContinuousLinearEquiv.equivOfInverse (forwardMap A R hR J) (inverseMap A R hR J)
    (by
      intro z
      apply Subtype.ext
      change (z.val.1 + R (J z.val.2) - R (J z.val.2),z.val.2) = z.val
      exact Prod.ext (add_sub_cancel_right _ _) rfl)
    (by
      intro kv
      apply Prod.ext
      · apply Subtype.ext
        change kv.1.val - R (J kv.2) + R (J kv.2) = kv.1.val
        exact sub_add_cancel _ _
      · rfl)

theorem kernelEquiv_fst (z : (A.coprod J).ker) :
    ((kernelEquiv A R hR J z).1 : E) = z.val.1 + R (J z.val.2) := rfl

theorem kernelEquiv_snd (z : (A.coprod J).ker) :
    (kernelEquiv A R hR J z).2 = z.val.2 := rfl

theorem kernelEquiv_symm (kv : A.ker × V) :
    ((kernelEquiv A R hR J).symm kv : E × V) = (kv.1.val - R (J kv.2),kv.2) := rfl

section Family
variable {B : Type*} [TopologicalSpace B]
variable (D : B → E →L[𝕜] F) (S : B → F →L[𝕜] E) (P : B → V →L[𝕜] F)
  (hS : ∀ b, (D b).comp (S b) = ContinuousLinearMap.id 𝕜 F)
  (hSc : Continuous S) (hPc : Continuous P)

/-- The enlarged actual kernel family with inherited ambient topology. -/
abbrev EnlargedTotal := {bz : B × (E × V) // D bz.1 bz.2.1 + P bz.1 bz.2.2 = 0}

/-- The original actual kernel family times the added parameter, in the
same original ambient product topology. -/
abbrev SplitTotal := {bz : B × (E × V) // D bz.1 bz.2.1 = 0}

/-- ONE base-preserving homeomorphism identifies the actual enlarged
kernel family with the original kernel family and added parameter. -/
def totalHomeomorph : EnlargedTotal D P ≃ₜ SplitTotal (V := V) D where
  toFun bz := ⟨(bz.val.1,(bz.val.2.1 + S bz.val.1 (P bz.val.1 bz.val.2.2),bz.val.2.2)),by
    rw [map_add,apply_rightInverse _ _ (hS bz.val.1)]
    exact bz.property⟩
  invFun bz := ⟨(bz.val.1,(bz.val.2.1 - S bz.val.1 (P bz.val.1 bz.val.2.2),bz.val.2.2)),by
    rw [map_sub,apply_rightInverse _ _ (hS bz.val.1),bz.property,zero_sub,neg_add_cancel]⟩
  left_inv bz := Subtype.ext (Prod.ext rfl
    (Prod.ext (add_sub_cancel_right bz.val.2.1 (S bz.val.1 (P bz.val.1 bz.val.2.2))) rfl))
  right_inv bz := Subtype.ext (Prod.ext rfl
    (Prod.ext (sub_add_cancel bz.val.2.1 (S bz.val.1 (P bz.val.1 bz.val.2.2))) rfl))
  continuous_toFun := by
    have hb : Continuous (fun bz : EnlargedTotal D P => bz.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have hx : Continuous (fun bz : EnlargedTotal D P => bz.val.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    have hv : Continuous (fun bz : EnlargedTotal D P => bz.val.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    exact (hb.prodMk ((hx.add ((hSc.comp hb).clm_apply ((hPc.comp hb).clm_apply hv))).prodMk hv)).subtype_mk _
  continuous_invFun := by
    have hb : Continuous (fun bz : SplitTotal (V := V) D => bz.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have hx : Continuous (fun bz : SplitTotal (V := V) D => bz.val.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    have hv : Continuous (fun bz : SplitTotal (V := V) D => bz.val.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    exact (hb.prodMk ((hx.sub ((hSc.comp hb).clm_apply ((hPc.comp hb).clm_apply hv))).prodMk hv)).subtype_mk _

theorem totalHomeomorph_base (bz : EnlargedTotal D P) :
    (totalHomeomorph D S P hS hSc hPc bz).val.1 = bz.val.1 := rfl

theorem totalHomeomorph_fiber (b : B) (z : ((D b).coprod (P b)).ker) :
    (totalHomeomorph D S P hS hSc hPc ⟨(b,z.val),z.property⟩).val.2 =
      (((kernelEquiv (D b) (S b) (hS b) (P b) z).1 : E),
        (kernelEquiv (D b) (S b) (hS b) (P b) z).2) := rfl
end Family
end IndexTheory.Index.StabilizationTransition
#lint- only unusedArguments simpNF synTaut

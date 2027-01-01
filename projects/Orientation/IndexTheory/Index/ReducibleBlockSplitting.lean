import IndexTheory.Index.OriginalProductCircleAction
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ReducibleBlockSplitting
open OriginalProductCircleAction
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual derivative shape at a physical-zero reducible: the Dirac
spinor derivative and negative curvature derivative, on the original product. -/
def block (D : E →L[ℂ] F) (L : P →L[ℝ] Z) : (P × E) →L[ℝ] F × Z :=
  ((D.restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ P E)).prod
    (-L.comp (ContinuousLinearMap.fst ℝ P E))

@[simp] theorem block_apply (D : E →L[ℂ] F) (L : P →L[ℝ] Z) (x : P × E) :
    block D L x = (D x.2,-L x.1) := rfl

/- The genuine complex Dirac operator is bijective on its actual orthogonal
kernel complement. This retains the original Hermitian spinor norm. -/
omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem orthogonal_bijective [CompleteSpace E] (D : E →L[ℂ] F)
    (hD : Function.Surjective D) : Function.Bijective (D.comp D.kerᗮ.subtypeL) := by
  let : CompleteSpace D.ker := D.isClosed_ker.completeSpace_coe
  constructor
  · intro x y h
    change D (x : E)=D (y : E) at h
    have hk : (x : E)-(y : E) ∈ D.ker := by
      change D ((x : E)-(y : E))=0
      rw [map_sub,h,sub_self]
    have ho := D.kerᗮ.sub_mem x.property y.property
    exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp (ho _ hk)))
  · intro y
    obtain ⟨x,hx⟩ := hD y
    obtain ⟨k,hk,ho⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := D.ker) x
    refine ⟨⟨x-k,ho⟩,?_⟩
    change D (x-k)=y
    change D k=0 at hk
    rw [map_sub,hk,sub_zero,hx]

/-- The spinor inverse is genuinely complex linear. Orthogonality is used only
in this complete Hilbert factor, never on the maximum-norm product. -/
def spinorInverse [CompleteSpace E] [CompleteSpace F]
    (D : E →L[ℂ] F) (hD : Function.Surjective D) : F →L[ℂ] E :=
  D.kerᗮ.subtypeL.comp
    (ContinuousLinearEquiv.ofBijective (D.comp D.kerᗮ.subtypeL)
      (LinearMap.ker_eq_bot.mpr (orthogonal_bijective D hD).1)
      (LinearMap.range_eq_top.mpr (orthogonal_bijective D hD).2)).symm.toContinuousLinearMap

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
@[simp] theorem apply_spinorInverse [CompleteSpace E] [CompleteSpace F]
    (D : E →L[ℂ] F) (hD : Function.Surjective D) (y : F) :
    D (spinorInverse D hD y) = y :=
  (ContinuousLinearEquiv.ofBijective (D.comp D.kerᗮ.subtypeL)
    (LinearMap.ker_eq_bot.mpr (orthogonal_bijective D hD).1)
    (LinearMap.range_eq_top.mpr (orthogonal_bijective D hD).2)).apply_symm_apply y

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem spinorInverse_circle [CompleteSpace E] [CompleteSpace F]
    (D : E →L[ℂ] F) (hD : Function.Surjective D) (z : Circle) (y : F) :
    spinorInverse D hD ((z : ℂ) • y) = (z : ℂ) • spinorInverse D hD y :=
  (spinorInverse D hD).map_smul (z : ℂ) y

/-- The bounded right inverse combines the supplied genuine curvature inverse
and the constructed spinor inverse, preserving the original product norm. -/
def rightInverse [CompleteSpace E] [CompleteSpace F]
    (D : E →L[ℂ] F) (hD : Function.Surjective D) (T3 : Z →L[ℝ] P) :
    (F × Z) →L[ℝ] P × E :=
  (-T3.comp (ContinuousLinearMap.snd ℝ F Z)).prod
    (((spinorInverse D hD).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ F Z))

@[simp] theorem rightInverse_apply [CompleteSpace E] [CompleteSpace F]
    (D : E →L[ℂ] F) (hD : Function.Surjective D) (T3 : Z →L[ℝ] P) (y : F × Z) :
    rightInverse D hD T3 y = (-T3 y.2,spinorInverse D hD y.1) := rfl

theorem comp_rightInverse [CompleteSpace E] [CompleteSpace F]
    (D : E →L[ℂ] F) (hD : Function.Surjective D)
    (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hr : L.comp T3=ContinuousLinearMap.id ℝ Z) :
    (block D L).comp (rightInverse D hD T3)=ContinuousLinearMap.id ℝ (F × Z) := by
  apply ContinuousLinearMap.ext
  intro y
  apply Prod.ext
  · exact apply_spinorInverse D hD y.1
  · change -L (-T3 y.2) = y.2
    rw [map_neg,neg_neg]
    exact congrArg (fun A : Z →L[ℝ] Z => A y.2) hr

theorem rightInverse_circle [CompleteSpace E] [CompleteSpace F]
    (D : E →L[ℂ] F) (hD : Function.Surjective D) (T3 : Z →L[ℝ] P)
    (z : Circle) (y : F × Z) :
    rightInverse D hD T3 (fixedSecond F Z z y) =
      fixedFirst P E z (rightInverse D hD T3 y) := by
  apply Prod.ext
  · rfl
  · exact spinorInverse_circle D hD z y.1

/-- The literal derivative kernel is the original complex Dirac kernel with its
inherited norm, carried into the zero connection direction by a real isometry. -/
def kernelEquiv (D : E →L[ℂ] F) (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P) :
    D.ker ≃ₗᵢ[ℝ] (block D L).ker where
  toFun v := ⟨(0,v),by change (D (v : E),-L 0)=0; simp⟩
  invFun x := ⟨x.val.2,by
    have hx := congrArg Prod.fst x.property
    exact hx⟩
  left_inv v := rfl
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · have hx := congrArg Prod.snd x.property
      change -L x.val.1=0 at hx
      have hL : L x.val.1=0 := neg_eq_zero.mp hx
      have h := congrArg (fun A : P →L[ℝ] P => A x.val.1) hl
      change T3 (L x.val.1)=x.val.1 at h
      rw [hL,map_zero] at h
      exact h
    · rfl
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact (zero_add (0 : P)).symm
    · rfl
  map_smul' r x := by
    apply Subtype.ext
    apply Prod.ext
    · exact (smul_zero r).symm
    · rfl
  norm_map' v := by
    change max ‖(0 : P)‖ ‖(v : E)‖=‖v‖
    rw [norm_zero,max_eq_right (norm_nonneg _)]
    rfl
end IndexTheory.Index.ReducibleBlockSplitting
#lint- only unusedArguments simpNF synTaut

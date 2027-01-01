import IndexTheory.Index.ActualAffineKernelFamily
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.JoinedKernelRightInverse
variable {X F Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Correct the curvature target after solving the actual universal equation. -/
def residual (Q : X →L[ℝ] Z) (S : F →L[ℝ] X) : F × Z →L[ℝ] Z :=
  ContinuousLinearMap.snd ℝ F Z - Q.comp (S.comp (ContinuousLinearMap.fst ℝ F Z))

/-- An explicit bounded inverse for the joined equation is built from the
actual universal split and the actual restricted augmentation inverse. -/
def rightInverse (A : X →L[ℝ] F) (Q : X →L[ℝ] Z) (W : Submodule ℝ Z)
    (S : F →L[ℝ] X) (R : Z →L[ℝ] A.ker × W) : F × Z →L[ℝ] X × W :=
  ((S.comp (ContinuousLinearMap.fst ℝ F Z) +
    A.ker.subtypeL.comp (((ContinuousLinearMap.fst ℝ A.ker W).comp R).comp (residual Q S))).prod
    (((ContinuousLinearMap.snd ℝ A.ker W).comp R).comp (residual Q S)))

/-- Both equations are solved on the SAME original maximum-norm products;
the real stabilizer W is retained without an extra target stabilization. -/
theorem comp_rightInverse (A : X →L[ℝ] F) (Q : X →L[ℝ] Z) (W : Submodule ℝ Z)
    (S : F →L[ℝ] X) (hS : A.comp S = ContinuousLinearMap.id ℝ F)
    (R : Z →L[ℝ] A.ker × W)
    (hR : ((Q.comp A.ker.subtypeL).coprod W.subtypeL).comp R = ContinuousLinearMap.id ℝ Z) :
    (ActualAffineKernelFamily.joined A Q W).comp (rightInverse A Q W S R) =
      ContinuousLinearMap.id ℝ (F × Z) := by
  apply ContinuousLinearMap.ext
  intro y
  let c := y.2 - Q (S y.1)
  have hs : A (S y.1) = y.1 := congrArg (fun T : F →L[ℝ] F => T y.1) hS
  have hc : Q (R c).1.val + ((R c).2 : Z) = c :=
    congrArg (fun T : Z →L[ℝ] Z => T c) hR
  apply Prod.ext
  · change A (S y.1 + (R c).1.val) = y.1
    have hk : A (R c).1.val = 0 := (R c).1.property
    rw [map_add,hk,add_zero,hs]
  · change Q (S y.1 + (R c).1.val) + ((R c).2 : Z) = y.2
    rw [map_add,add_assoc,hc]
    dsimp [c]
    abel
end IndexTheory.Index.JoinedKernelRightInverse
#lint- only unusedArguments simpNF synTaut

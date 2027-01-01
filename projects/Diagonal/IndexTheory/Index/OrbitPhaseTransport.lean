import IndexTheory.Index.OrbitPhaseOrientation
import IndexTheory.Index.RegularKernelOrientationTransport
import Mathlib.Tactic.Linter

/-! Transport between different equation kernels, followed by the genuine
phase correction. The positive vertical vector is transported exactly.
The split square retains its actual vertical shear. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.Index.OrbitPhaseTransport

open RegularKernelOrientationTransport OrbitPhaseKernelEquiv SplitOrientationShear

variable {X Y F G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def pulledPhase (T : X ≃L[ℝ] Y) (L : X →L[ℝ] ℝ) : Y →L[ℝ] ℝ :=
  L.comp T.symm.toContinuousLinearMap

variable (A : X →L[ℝ] F) (B : Y →L[ℝ] G)
  (T : X ≃L[ℝ] Y) (U : F ≃L[ℝ] G)
  (hAB : ∀ x, B (T x) = U (A x))
  (L : X →L[ℝ] ℝ) (M : Y →L[ℝ] ℝ)

omit M in
include hAB in
theorem joint_intertwines (x : X) :
    (B.prod (pulledPhase T L)) (T x) =
      (U.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) ((A.prod L) x) := by
  apply Prod.ext
  · exact hAB x
  · change L (T.symm (T x)) = L x
    rw [T.symm_apply_apply]

omit M in
def rawPhaseEquiv : (A.prod L).ker ≃L[ℝ] (B.prod (pulledPhase T L)).ker :=
  RegularKernelOrientationTransport.kernelEquiv (A.prod L) (B.prod (pulledPhase T L))
    T (U.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    (joint_intertwines A B T U hAB L)

variable (w : X) (hw : A w = 0) (hL : L w ≠ 0) (hM : M (T w) ≠ 0)

omit L M hL hM in
include hAB hw in
theorem transported_tangent : B (T w) = 0 := by rw [hAB, hw, map_zero]

omit A B U hAB M hw hM in
include hL in
theorem pulled_transverse : pulledPhase T L (T w) ≠ 0 := by
  change L (T.symm (T w)) ≠ 0
  rwa [T.symm_apply_apply]

def correctedEquiv : (A.prod L).ker ≃L[ℝ] (B.prod M).ker :=
  (rawPhaseEquiv A B T U hAB L).trans
    (OrbitPhaseKernelEquiv.kernelEquiv B (pulledPhase T L) M (T w)
      (transported_tangent A B T U hAB w hw) (pulled_transverse T L w hL) hM)

theorem correctedEquiv_apply (k : (A.prod L).ker) :
    (correctedEquiv A B T U hAB L M w hw hL hM k).val =
      T k.val - (M (T k.val) / M (T w)) • T w := by
  unfold correctedEquiv
  rw [ContinuousLinearEquiv.trans_apply, OrbitPhaseKernelEquiv.kernelEquiv_apply]
  rfl

omit B U hAB hw hL hM in
def correction : (A.prod L).ker →L[ℝ] ℝ :=
  (-((M (T w))⁻¹ • M)).comp (T.toContinuousLinearMap.comp (A.prod L).ker.subtypeL)

omit B U hAB hw hL hM in
theorem correction_apply (k : (A.prod L).ker) :
    correction A T L M w k = -(M (T k.val) / M (T w)) := by
  change -((M (T w))⁻¹ * M (T k.val)) = _
  rw [div_eq_mul_inv, mul_comm]

theorem split_square :
    ((LinearEquiv.refl ℝ ℝ).prodCongr
      (correctedEquiv A B T U hAB L M w hw hL hM).toLinearEquiv).trans
        (OrbitDirectionKernelSplit.split B M (T w)
          (transported_tangent A B T U hAB w hw) hM).toLinearEquiv =
      (((shear (correction A T L M w)).trans
        (OrbitDirectionKernelSplit.split A L w hw hL)).toLinearEquiv.trans
          (RegularKernelOrientationTransport.kernelEquiv A B T U hAB).toLinearEquiv) := by
  apply LinearEquiv.ext
  intro v
  apply Subtype.ext
  change (OrbitDirectionKernelSplit.split B M (T w)
      (transported_tangent A B T U hAB w hw) hM
      (v.1, correctedEquiv A B T U hAB L M w hw hL hM v.2)).val =
    T ((OrbitDirectionKernelSplit.split A L w hw hL
      (v.1 + correction A T L M w v.2, v.2)).val)
  rw [OrbitDirectionKernelSplit.split_apply, OrbitDirectionKernelSplit.split_apply,
    correctedEquiv_apply, correction_apply, map_add, map_smul, add_smul, neg_smul]
  abel

/-- Orientation of the original equation kernel transports to the corrected
phase kernel. No orientation of either phase kernel is supplied. -/
theorem preserves_orientation
    {ιK ιA : Type*} [Fintype ιK] [DecidableEq ιK]
    [Fintype ιA] [DecidableEq ιA]
    (b : Module.Basis ιK ℝ (A.prod L).ker)
    (b' : Module.Basis ιK ℝ (B.prod M).ker)
    (σ : Fin 1 ⊕ ιK ≃ ιA)
    (o : Orientation ℝ A.ker ιA) (o' : Orientation ℝ B.ker ιA)
    (ho : Orientation.map ιA
      (RegularKernelOrientationTransport.kernelEquiv A B T U hAB).toLinearEquiv o = o') :
    Orientation.map ιK (correctedEquiv A B T U hAB L M w hw hL hM).toLinearEquiv
      (OrbitPhaseOrientation.orientation A L w hw hL b σ o) =
      OrbitPhaseOrientation.orientation B M (T w)
        (transported_tangent A B T U hAB w hw) hM b' σ o' := by
  let bR := Module.Basis.singleton (Fin 1) ℝ
  let S := OrbitDirectionKernelSplit.split A L w hw hL
  let S' := OrbitDirectionKernelSplit.split B M (T w)
    (transported_tangent A B T U hAB w hw) hM
  let C := correction A T L M w
  have hs := orientation_shear bR b σ S C o
  have hn := KernelCancellationNaturality.inducedOrientation_naturality bR b b' σ
    ((shear C).trans S).toLinearEquiv S'.toLinearEquiv
    (correctedEquiv A B T U hAB L M w hw hL hM).toLinearEquiv
    (RegularKernelOrientationTransport.kernelEquiv A B T U hAB).toLinearEquiv
    (split_square A B T U hAB L M w hw hL hM) o o' ho
  rw [hs] at hn
  exact hn

end IndexTheory.Index.OrbitPhaseTransport

#lint- only unusedArguments simpNF checkType synTaut

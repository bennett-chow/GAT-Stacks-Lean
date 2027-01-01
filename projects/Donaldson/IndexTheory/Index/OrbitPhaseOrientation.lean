import IndexTheory.Index.OrbitDirectionKernelSplit
import IndexTheory.Index.SplitOrientationShear
import IndexTheory.Index.KernelCancellationNaturality
import Mathlib.Tactic.Linter

/-! Orient phase kernels by cancelling the same actual orbit direction.
The existing phase correction preserves this orientation. The proof retains
the correction's vertical shear rather than pretending the two splittings
commute without it. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.Index.OrbitPhaseOrientation

open DifferentialGeometry.Topology.Manifold SplitOrientationShear

variable {X F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (A : X →L[ℝ] F) (L M : X →L[ℝ] ℝ) (w : X)
  (hw : A w = 0) (hLw : L w ≠ 0) (hMw : M w ≠ 0)

def correction : (A.prod L).ker →L[ℝ] ℝ :=
  (-((M w)⁻¹ • M)).comp (A.prod L).ker.subtypeL

theorem correction_apply (k : (A.prod L).ker) :
    correction A L M w k = -(M k.val / M w) := by
  change -((M w)⁻¹ * M k.val) = _
  rw [div_eq_mul_inv, mul_comm]

theorem split_square :
    ((LinearEquiv.refl ℝ ℝ).prodCongr
      (OrbitPhaseKernelEquiv.kernelEquiv A L M w hw hLw hMw).toLinearEquiv).trans
        (OrbitDirectionKernelSplit.split A M w hw hMw).toLinearEquiv =
      ((shear (correction A L M w)).trans
        (OrbitDirectionKernelSplit.split A L w hw hLw)).toLinearEquiv := by
  apply LinearEquiv.ext
  intro v
  apply Subtype.ext
  change (OrbitDirectionKernelSplit.split A M w hw hMw
    (v.1, OrbitPhaseKernelEquiv.kernelEquiv A L M w hw hLw hMw v.2)).val =
    (OrbitDirectionKernelSplit.split A L w hw hLw
      (v.1 + correction A L M w v.2, v.2)).val
  rw [OrbitDirectionKernelSplit.split_apply, OrbitDirectionKernelSplit.split_apply,
    OrbitPhaseKernelEquiv.kernelEquiv_apply, correction_apply, add_smul, neg_smul]
  abel

variable {ιK ιA : Type*}
  [Fintype ιK] [DecidableEq ιK] [Fintype ιA] [DecidableEq ιA]

omit M hMw in
def orientation (b : Module.Basis ιK ℝ (A.prod L).ker)
    (σ : Fin 1 ⊕ ιK ≃ ιA) (o : Orientation ℝ A.ker ιA) :
    Orientation ℝ (A.prod L).ker ιK :=
  splitInducedOrientation (Module.Basis.singleton (Fin 1) ℝ) b σ
    (OrbitDirectionKernelSplit.split A L w hw hLw).toLinearEquiv o

/-- Actual phase correction preserves orientation after cancelling the
same vertical orbit vector. No quotient-orientation premise is used. -/
theorem phase_change_preserves
    (b : Module.Basis ιK ℝ (A.prod L).ker)
    (b' : Module.Basis ιK ℝ (A.prod M).ker)
    (σ : Fin 1 ⊕ ιK ≃ ιA) (o : Orientation ℝ A.ker ιA) :
    Orientation.map ιK (OrbitPhaseKernelEquiv.kernelEquiv A L M w hw hLw hMw).toLinearEquiv
        (orientation A L w hw hLw b σ o) =
      orientation A M w hw hMw b' σ o := by
  let bR := Module.Basis.singleton (Fin 1) ℝ
  let S := OrbitDirectionKernelSplit.split A L w hw hLw
  let S' := OrbitDirectionKernelSplit.split A M w hw hMw
  let C := correction A L M w
  have hs := orientation_shear bR b σ S C o
  have hn := KernelCancellationNaturality.inducedOrientation_naturality bR b b' σ
    ((shear C).trans S).toLinearEquiv S'.toLinearEquiv
    (OrbitPhaseKernelEquiv.kernelEquiv A L M w hw hLw hMw).toLinearEquiv
    (LinearEquiv.refl ℝ A.ker)
    (by
      simpa only [LinearEquiv.trans_refl] using split_square A L M w hw hLw hMw)
    o o (by simp)
  rw [hs] at hn
  exact hn

end IndexTheory.Index.OrbitPhaseOrientation

#lint- only unusedArguments simpNF checkType synTaut

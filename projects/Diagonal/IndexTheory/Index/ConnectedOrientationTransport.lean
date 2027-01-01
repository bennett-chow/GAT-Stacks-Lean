import IndexTheory.Index.ComplexReferenceOrientation
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ConnectedOrientationTransport
open Set Module
variable {B E : Type*} [TopologicalSpace B] [PreconnectedSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sign of the determinant of a continuous family of genuine coordinate
equivalences cannot change on a connected parameter space. -/
theorem det_pos (e : B → E ≃L[ℝ] E)
    (hc : Continuous (fun b => (e b : E →L[ℝ] E)))
    (b₀ : B) (h₀ : 0 < (e b₀).toLinearEquiv.toLinearMap.det) (b : B) :
    0 < (e b).toLinearEquiv.toLinearMap.det := by
  have hd : Continuous (fun b => (e b).toLinearEquiv.toLinearMap.det) :=
    ContinuousLinearMap.continuous_det.comp hc
  by_contra h
  obtain ⟨c,hc₀⟩ := intermediate_value_univ b b₀ hd
    (show (0 : ℝ) ∈ Icc ((e b).toLinearEquiv.toLinearMap.det)
      ((e b₀).toLinearEquiv.toLinearMap.det) from ⟨le_of_not_gt h,le_of_lt h₀⟩)
  exact (e c).toLinearEquiv.isUnit_det'.ne_zero hc₀

/-- Orientation agreement at a single actual coordinate change propagates
through a continuous family of invertible changes. No sign is assumed away
from the reference point. -/
theorem orientation_preserved [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (o : Orientation ℝ E ι) (hι : Fintype.card ι = finrank ℝ E)
    (e : B → E ≃L[ℝ] E) (hc : Continuous (fun b => (e b : E →L[ℝ] E)))
    (b₀ : B) (h₀ : Orientation.map ι (e b₀).toLinearEquiv o = o) (b : B) :
    Orientation.map ι (e b).toLinearEquiv o = o := by
  apply (Orientation.map_eq_iff_det_pos o (e b).toLinearEquiv hι).mpr
  exact det_pos e hc b₀
    ((Orientation.map_eq_iff_det_pos o (e b₀).toLinearEquiv hι).mp h₀) b

section ComplexReference
variable {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℂ EC]
  [FiniteDimensional ℂ EC]

/-- An actual complex-linear reference change calibrates the sign along
an arbitrary connected continuous family of real kernel-coordinate changes.
The family need not be complex-linear away from the reference. -/
theorem complex_reference_preserved
    (e : B → EC ≃L[ℝ] EC) (hc : Continuous (fun b => (e b : EC →L[ℝ] EC)))
    (b₀ : B) (ec : EC ≃L[ℂ] EC) (he : e b₀ = ec.restrictScalars ℝ) (b : B) :
    Orientation.map (Fin (finrank ℂ EC) × Fin 2) (e b).toLinearEquiv
      (ComplexReferenceOrientation.orientation (E := EC)) =
      ComplexReferenceOrientation.orientation (E := EC) := by
  let : FiniteDimensional ℝ EC := FiniteDimensional.trans ℝ ℂ EC
  apply orientation_preserved (ComplexReferenceOrientation.orientation (E := EC))
    (by simp [finrank_real_of_complex, Nat.mul_comm]) e hc b₀ ?_ b
  rw [he]
  exact ComplexReferenceOrientation.orientation_preserved ec.toLinearEquiv
end ComplexReference

end IndexTheory.Index.ConnectedOrientationTransport
#lint- only unusedArguments simpNF synTaut

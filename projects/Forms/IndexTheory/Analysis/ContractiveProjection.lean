import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! # Contractive idempotents on real inner-product spaces

The contraction estimate forces the image to be orthogonal to the kernel.
Completeness is needed only for the bundled star-operator conclusion.
-/
noncomputable section
open scoped RealInnerProductSpace InnerProductSpace
namespace ContinuousLinearMap
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem contractive_idempotent_inner_ker (P : V →L[ℝ] V)
    (hc : ∀ x, ‖P x‖ ≤ ‖x‖) (hi : ∀ x, P (P x) = P x)
    (x y : V) (hy : P y = 0) : ⟪P x, y⟫_ℝ = 0 := by
  let K := P.ker
  have hmin : ‖P x - (0 : V)‖ = ⨅ w : K, ‖P x - w‖ := by
    apply le_antisymm
    · apply le_ciInf
      intro w
      have hw : P w = 0 := w.property
      simpa only [sub_zero, map_sub, hi, hw] using hc (P x - w)
    · have hbound : BddBelow (Set.range fun w : K => ‖P x - w‖) :=
        ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
      exact ciInf_le hbound (0 : K)
  have ho := (K.norm_eq_iInf_iff_real_inner_eq_zero K.zero_mem).mp hmin y hy
  simpa only [sub_zero] using ho

private theorem contractive_idempotent_isSymmetric (P : V →L[ℝ] V)
    (hc : ∀ x, ‖P x‖ ≤ ‖x‖) (hi : ∀ x, P (P x) = P x) : P.IsSymmetric := by
  intro x y
  have hxy := contractive_idempotent_inner_ker P hc hi x (y - P y) (by
    rw [map_sub, hi, sub_self])
  have hyx := contractive_idempotent_inner_ker P hc hi y (x - P x) (by
    rw [map_sub, hi, sub_self])
  rw [inner_sub_right] at hxy hyx
  rw [real_inner_comm x (P y), real_inner_comm (P x) (P y)] at hyx
  change ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ
  linarith

/-- A contractive idempotent on a real inner-product space is symmetric. -/
theorem isSymmetric_of_isIdempotentElem_of_norm_le {P : V →L[ℝ] V}
    (hi : IsIdempotentElem P) (hc : ‖P‖ ≤ 1) : P.IsSymmetric := by
  apply contractive_idempotent_isSymmetric P
  · intro x
    exact (P.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hc)
  · intro x
    exact congrArg (fun Q : V →L[ℝ] V => Q x) hi

/-- A contractive idempotent on a real Hilbert space is an orthogonal projection. -/
theorem isStarProjection_of_isIdempotentElem_of_norm_le [CompleteSpace V]
    {P : V →L[ℝ] V} (hi : IsIdempotentElem P) (hc : ‖P‖ ≤ 1) :
    IsStarProjection P :=
  ⟨hi, (isSymmetric_of_isIdempotentElem_of_norm_le hi hc).isSelfAdjoint⟩

end ContinuousLinearMap

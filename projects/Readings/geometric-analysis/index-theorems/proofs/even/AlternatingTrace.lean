import PairAlternation
import RadialTrace

/-! The factor -2(k+1) in Chern's calculation. -/
set_option maxHeartbeats 2800000
noncomputable section
open Bundle DifferentialGeometry Equiv Equiv.Perm
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.EvenRank
variable {d : ℕ}

variable [NeZero d] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [I.Boundaryless]

theorem alternating_trace (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M d)
    (x : M) (u : TangentSpace I x) (hu : g.inner x u u = 1)
    (k : ℕ) (hd : 2*k+1 < d) (P W : Fin d → TangentSpace I x)
    (hw : ∀ i, g.inner x u (W i) = 0) :
    (∑ τ : Perm (Fin d), sign τ • pairedVolume g o 0 (k+1) x (mixedArgs (k+1) P W τ)) =
      -2 * ((k : ℝ)+1) * ∑ τ : Perm (Fin d), sign τ • pairedVolume g o 2 k x
        (firstPair k hd P W u (fun a b => riemannOp (LeviCivita g) x a b u) τ) := by
  let R := fun a b => riemannOp (LeviCivita g) x a b u
  let v := mixedArgs (k+1) P W
  let T := pairedVolume g o 2 k x
  let D (j : Fin (k+1)) (τ : Perm (Fin d)) := T (selectPair j.val (by omega) u R (v τ))
  have ht (τ : Perm (Fin d)) : pairedVolume g o 0 (k+1) x (mixedArgs (k+1) P W τ) =
      -2 * ∑ j, D j τ := by
    have h0 : normalSum (pairedVolume g o 0 (k+1) x) (g.inner x u) u (2*(k+1)) (v τ) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hi
      · simp only [v,mixedArgs,ite_eq_right (not_lt.mpr hi),hw,zero_mul]
      rfl
    have H := trace_with_remainder g o x u hu (k+1) (by omega) (v τ)
    rw [h0,sub_zero] at H
    exact H
  have hsm (τ : Perm (Fin d)) : sign τ • (-2 * ∑ j, D j τ) =
      -2 * ∑ j, sign τ • D j τ := by rw [← Finset.smul_sum,mul_smul_comm]
  simp_rw [ht,hsm]
  rw [← Finset.mul_sum,Finset.sum_comm,mul_assoc]
  have hs (j : Fin (k+1)) : (∑ τ : Perm (Fin d), sign τ • D j τ) =
      ∑ τ : Perm (Fin d), sign τ • T (firstPair k hd P W u R τ) :=
    (same_pair k hd P W u R T j).symm
  simp_rw [hs]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
end IndexTheory.EvenRank

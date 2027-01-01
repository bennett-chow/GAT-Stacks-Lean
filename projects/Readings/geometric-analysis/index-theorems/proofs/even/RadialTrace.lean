import SelectPair

/-! Resolve a unit normal through a product with k curvature pairs. -/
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

theorem trace_with_remainder (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M d)
    (x : M) (u : TangentSpace I x) (hu : g.inner x u u = 1)
    (k : ℕ) (hd : 2*k ≤ d) (v : Fin d → TangentSpace I x) :
    pairedVolume g o 0 k x v - normalSum (pairedVolume g o 0 k x) (g.inner x u) u (2*k) v =
      -2 * ∑ j : Fin k, pairedVolume g o 2 (k-1) x
        (selectPair j.val (by omega) u (fun a b => riemannOp (LeviCivita g) x a b u) v) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  obtain ⟨e,he,_⟩ := exists_pos_metricOrthonormalBasis g o x (Nat.pos_of_ne_zero (NeZero.ne d))
  induction k generalizing v with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty,mul_zero]
    change metricVolumeForm g o x v - normalSum (metricVolumeForm g o x) (g.inner x u) u 0 v = 0
    rw [normalSum_volume _ e _ _ hu,sub_self]
  | succ k ih =>
    have h : 2*k+1 < d := by omega
    let a : Fin d := ⟨2*k,by omega⟩
    let b : Fin d := ⟨2*k+1,h⟩
    let R := riemannOp (LeviCivita g) x (v a) (v b)
    let T := pairedVolume g o 0 k x
    let U := pairedVolume g o 0 (k+1) x
    let S := fun p q => riemannOp (LeviCivita g) x p q u
    have hs : T (fillPair v (2*k) (R u) u) = -T (fillPair v (2*k) u (R u)) := by
      rw [← swap_fill v _ h u (R u)]
      exact free_swap g o 0 k (by omega) x _ a b (by simp [a,b])
        (Or.inr (by simp [a])) (Or.inr (by simp [b]))
    have hC (w : Fin d → TangentSpace I x) (ha : w a = v a) (hb : w b = v b) :
        U w = ∑ j, T (fillPair w (2*k) (R (e j)) (e j)) := by
      unfold U
      rw [single_trace g o 0 k (by omega) x e he]
      simp only [Nat.zero_add]
      unfold a at ha
      unfold b at hb
      rw [ha,hb]
    have hstep := normal_step T U (g.inner x) e he R
      (riemannOp_metric_skew g x (v a) (v b)) v (2*k) h u hs hC
    rw [Nat.mul_succ,hstep,Fin.sum_univ_castSucc]
    let Y (i : Fin d) := fillPair v (2*k) (R (e i)) (e i)
    have hsum : (∑ i, (T (Y i) - normalSum T (g.inner x u) u (2*k) (Y i))) =
        -2 * ∑ j : Fin k, pairedVolume g o 2 k x (selectPair j.val (by omega) u S v) := by
      simp_rw [show ∀ i, T (Y i) - normalSum T (g.inner x u) u (2*k) (Y i) = _ from
        fun i => ih (by omega) (Y i)]
      rw [← Finset.mul_sum,Finset.sum_comm]
      apply congrArg
      apply Finset.sum_congr rfl
      intro j _
      exact assemble_later g o k h x v u S e he j
    change (∑ i, (T (Y i) - normalSum T (g.inner x u) u (2*k) (Y i))) - _ =
      -2 * ((∑ j : Fin k, pairedVolume g o 2 k x (selectPair j.val (by omega) u S v)) +
      pairedVolume g o 2 k x (fillPair (v ∘ (turn k h).symm) 0 u (R u)))
    rw [hsum,move_pair]
    unfold T
    ring_nf
    rfl
end IndexTheory.EvenRank

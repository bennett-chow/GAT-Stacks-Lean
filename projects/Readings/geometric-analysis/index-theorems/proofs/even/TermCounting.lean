import FrameArguments

/-! Count the derivative of the tautological section once, and each possible
derivative of its covariant differential once. -/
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

theorem vector_term (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M d)
    (k : ℕ) (h : 2*k < d) (x : M) (P W : Fin d → TangentSpace I x)
    (u : TangentSpace I x) :
    (∑ τ : Perm (Fin d), sign τ • pairedVolume g o 1 k x
      (Function.update (frameArgs k P W u τ) 0 (W (τ 0)))) =
    ∑ τ : Perm (Fin d), sign τ • pairedVolume g o 0 k x (mixedArgs k P W τ) := by
  symm
  apply reindex_signed (slide 0 k (by omega))
  intro τ
  rw [slide_sign,one_smul,shift_vector_args k h,move_free g o 0 k (by omega)]

theorem one_curve_term (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M d)
    (k : ℕ) (h : 2*k+1 < d) (x : M) (P W : Fin d → TangentSpace I x)
    (u : TangentSpace I x) (R : TangentSpace I x → TangentSpace I x → TangentSpace I x)
    (t : Fin d) (ht : 2*k < t.val) :
    (∑ τ : Perm (Fin d), sign τ • pairedVolume g o 1 k x (curveArgs k P W u R t τ)) =
    ∑ τ : Perm (Fin d), sign τ • pairedVolume g o 2 k x (firstPair k h P W u R τ) := by
  let a : Fin d := ⟨2*k+1,h⟩
  trans ∑ τ : Perm (Fin d), sign τ • pairedVolume g o 1 k x (curveArgs k P W u R a τ)
  · by_cases he : a = t
    · rw [he]
    apply reindex_signed (swap a t)
    intro τ
    have ha : 2*k < a.val := by simp [a]
    rw [sign_swap he,swap_curve_args _ _ _ _ _ _ _ ha ht,
      free_swap g o 1 k (by omega) x _ a t he (Or.inr (by omega)) (Or.inr (by omega))]
    simp
  apply reindex_signed (slide 1 k (by omega))
  intro τ
  unfold a
  rw [slide_sign,one_smul,shift_curve_args,move_free g o 1 k (by omega)]

variable {n : ℕ}
theorem curve_count (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n+1))
    (k : ℕ) (h : 2*k+1 < n+1) (x : M) (P W : Fin (n+1) → TangentSpace I x)
    (u : TangentSpace I x) (R : TangentSpace I x → TangentSpace I x → TangentSpace I x) :
    (∑ τ : Perm (Fin (n+1)), sign τ • (∑ j : Fin n, if j.val < 2*k then (0 : ℝ) else
        pairedVolume g o 1 k x (curveArgs k P W u R j.succ τ))) =
    ((n-2*k : ℕ) : ℝ) * ∑ τ : Perm (Fin (n+1)), sign τ •
      pairedVolume g o 2 k x (firstPair k h P W u R τ) := by
  let F (j : Fin n) (τ : Perm (Fin (n+1))) :=
    pairedVolume g o 1 k x (curveArgs k P W u R j.succ τ)
  let C := ∑ τ : Perm (Fin (n+1)), sign τ • pairedVolume g o 2 k x (firstPair k h P W u R τ)
  have hf (j : Fin n) : (∑ τ : Perm (Fin (n+1)), sign τ •
      (if j.val < 2*k then 0 else F j τ)) = if j.val < 2*k then 0 else C := by
    by_cases hj : j.val < 2*k
    · simp [hj]
    simp only [ite_eq_right hj]
    exact one_curve_term g o k h x P W u R j.succ (by simp;omega)
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  change (∑ j : Fin n, ∑ τ : Perm (Fin (n+1)), sign τ •
    (if j.val < 2*k then 0 else F j τ)) = ((n-2*k : ℕ) : ℝ)*C
  simp_rw [hf]
  let a : Fin n := ⟨2*k,by omega⟩
  have he : (∑ j : Fin n, if j.val < 2*k then (0 : ℝ) else C) =
      ∑ _j ∈ Finset.Ici a, C := by
    rw [← Finset.inter_univ (Finset.Ici a), Finset.inter_comm,← Finset.filter_mem_eq_inter]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.mem_Ici,← not_lt,ite_not]
    rfl
  rw [he, Finset.sum_const,Fin.card_Ici,nsmul_eq_mul]
end IndexTheory.EvenRank

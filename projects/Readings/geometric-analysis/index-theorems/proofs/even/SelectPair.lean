import PairOrder
import TraceInduction

/-! Reassemble the last pair after selecting an earlier pair for contraction
with the unit normal. -/
set_option maxHeartbeats 2800000
noncomputable section
open Bundle DifferentialGeometry Equiv Equiv.Perm
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.EvenRank
variable {d : ℕ}

variable {V : Type*}

def selectPair (j : ℕ) (h : 2*j+1 < d) (u : V) (R : V → V → V) (v : Fin d → V) :=
  fillPair (v ∘ (turn j h).symm) 0 u (R (v ⟨2*j,by omega⟩) (v ⟨2*j+1,h⟩))

theorem select_later (j : ℕ) (h : 2*j+1 < d) (u : V) (R : V → V → V)
    (v : Fin d → V) (t : Fin d) (ht : 2*j+1 < t.val) :
    selectPair j h u R v t = v t := by
  have ht' : (turn j h).symm t = t := by
    ext
    rw [turn_back]
    split_ifs <;> omega
  simp [selectPair,fillPair,ht',show t.val ≠ 0 by omega,show t.val ≠ 1 by omega]

theorem select_fill (j : ℕ) (h : 2*j+1 < d) (u : V) (R : V → V → V)
    (v : Fin d → V) (l : ℕ) (hl : 2*j+1 < l) (a b : V) :
    selectPair j h u R (fillPair v l a b) = fillPair (selectPair j h u R v) l a b := by
  funext t
  by_cases ht : 2*j+1 < t.val
  · rw [select_later _ _ _ _ _ t ht]
    unfold fillPair
    rw [select_later _ _ _ _ _ t ht]
  have hv : ((turn j h).symm t).val < l := by rw [turn_back]; split_ifs <;> omega
  simp [selectPair,fillPair,show 2*j ≠ l by omega,show 2*j+1 ≠ l by omega,
    show 2*j ≠ l+1 by omega,show t.val ≠ l by omega,
    show t.val ≠ l+1 by omega,ne_of_lt hv,ne_of_lt (Nat.lt_succ_of_lt hv)]

theorem swap_fill (v : Fin d → V) (l : ℕ) (hl : l+1 < d) (a b : V) :
    fillPair v l a b ∘ swap ⟨l,by omega⟩ ⟨l+1,hl⟩ = fillPair v l b a := by
  funext t
  simp only [fillPair,Function.comp_apply,swap_apply_def,Fin.ext_iff,apply_ite Fin.val]
  split_ifs <;> first | rfl | contradiction | omega

variable [NeZero d] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [I.Boundaryless]

theorem assemble_later (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M d)
    (k : ℕ) (hd : 2*k+1 < d) (x : M) (v : Fin d → TangentSpace I x)
    (u : TangentSpace I x) (R : TangentSpace I x → TangentSpace I x → TangentSpace I x)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (j : Fin k) :
    (∑ i, pairedVolume g o 2 (k-1) x (selectPair j.val (by omega) u R
      (fillPair v (2*k) (riemannOp (LeviCivita g) x
        (v ⟨2*k,by omega⟩) (v ⟨2*k+1,hd⟩) (e i)) (e i)))) =
    pairedVolume g o 2 k x (selectPair j.val (by omega) u R v) := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ k =>
    rw [single_trace g o 2 k (by omega) x e he]
    apply Finset.sum_congr rfl
    intro i _
    rw [select_fill _ _ _ _ _ _ (by omega),
      select_later _ _ _ _ v _ (by simp only;omega),
      select_later _ _ _ _ v _ (by simp only;omega)]
    simp only [Nat.add_comm 2 (2*k),Nat.mul_succ, Nat.succ_sub_one]
end IndexTheory.EvenRank

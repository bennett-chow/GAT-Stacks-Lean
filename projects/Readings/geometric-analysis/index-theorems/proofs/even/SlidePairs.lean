import FreeSlots
/-! Shift one free slot, then two, with no change of sign. -/
set_option maxHeartbeats 2800000
noncomputable section
open Bundle DifferentialGeometry Equiv Equiv.Perm
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.EvenRank
variable {d : ℕ}

private theorem slide_fill {V : Type*} (v : Fin d → V) (s k : ℕ)
    (h : s+2*(k+1) < d) (u w : V) :
    fillPair v (s+1+2*k) u w ∘ slide s (k+1) h =
    fillPair (v ∘ slide s (k+1) h) (s+2*k) u w := by
  funext i
  simp only [Function.comp_apply,fillPair,slide_val]
  split_ifs <;> first | rfl | omega

variable [NeZero d] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem move_free (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M d)
    (s k : ℕ) (h : s+2*k < d) (x : M) (v : Fin d → TangentSpace I x) :
    pairedVolume g o (s+1) k x v = pairedVolume g o s k x (v ∘ slide s k h) := by
  induction k generalizing v with
  | zero => simp [slide,pairedVolume]
  | succ k ih =>
    have hl : s+1+2*k+1 < d := by omega
    have hd : s+2*k+1 < d := by omega
    let a : Fin d := ⟨s+2*k, by omega⟩
    let b : Fin d := ⟨s+2*k+1, by omega⟩
    let c : Fin d := ⟨s+2*k+2, by omega⟩
    have imm (w : Fin d → TangentSpace I x) :
        pairedVolume g o (s+1) k x w = pairedVolume g o s k x (w ∘ slide s (k+1) h) := by
      rw [ih (by omega),slide]
      let y := w ∘ slide s k (show s+2*k < d by omega)
      change pairedVolume g o s k x y = pairedVolume g o s k x ((y ∘ swap a b) ∘ swap b c)
      rw [free_swap g o _ _ (by omega) x _ b c (by simp [b,c]) (Or.inr (by simp [b]))
          (Or.inr (by simp [c])),
        free_swap g o _ _ (by omega) x _ a b (by simp [a,b]) (Or.inr (by simp [a]))
          (Or.inr (by simp [b])),neg_neg]
    have ha : slide s (k+1) h a = ⟨s+1+2*k,by omega⟩ := by
      ext; rw [slide_val]; simp only [a];split_ifs <;> omega
    have hb : slide s (k+1) h b = ⟨s+1+2*k+1,hl⟩ := by
      ext; rw [slide_val]; simp only [b];split_ifs <;> omega
    obtain ⟨e,he⟩ := exists_orthonormal_basis g x
    conv_rhs => rw [pairedVolume]
    rw [pairedVolume,dite_eq_left hl,dite_eq_left hd,
      insertCurvature_apply g _ hl _ x e he, insertCurvature_apply g _ hd _ x e he]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    change pairedVolume g o (s+1) k x (fillPair v (s+1+2*k) (e i) (e j)) * _ = _
    rw [imm (fillPair v (s+1+2*k) (e i) (e j)),slide_fill]
    simp only [Function.comp_apply,show slide s (k+1) h ⟨s+2*k,by omega⟩ = _ from ha,
      show slide s (k+1) h ⟨s+2*k+1,hd⟩ = _ from hb]
    rfl
end IndexTheory.EvenRank

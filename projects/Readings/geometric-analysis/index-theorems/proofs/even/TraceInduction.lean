import NormalTrace

/-! Keep the normal projections of the unused slots as a remainder.
Each new curvature pair contributes two further projections. -/
set_option maxHeartbeats 2800000
noncomputable section
open Bundle DifferentialGeometry Equiv Equiv.Perm
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.EvenRank
variable {d : ℕ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem normal_step (A : ContinuousMultilinearMap ℝ (fun _ : Fin d => V) ℝ)
    (C : (Fin d → V) → ℝ) (B : V →L[ℝ] V →L[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (R : V →L[ℝ] V) (hR : ∀ a b, B (R a) b + B a (R b) = 0)
    (v : Fin d → V) (l : ℕ) (h : l+1 < d) (u : V)
    (hA : A (fillPair v l (R u) u) = - A (fillPair v l u (R u)))
    (hC : ∀ w : Fin d → V, w ⟨l,by omega⟩ = v ⟨l,by omega⟩ →
      w ⟨l+1,h⟩ = v ⟨l+1,h⟩ → C w = ∑ j, A (fillPair w l (R (e j)) (e j))) :
    C v - normalSum C (B u) u (l+2) v =
      (∑ j, (A (fillPair v l (R (e j)) (e j)) -
        normalSum A (B u) u l (fillPair v l (R (e j)) (e j)))) -
      2 * A (fillPair v l u (R u)) := by
  let Y (j : ι) := fillPair v l (R (e j)) (e j)
  have hout : normalSum C (B u) u (l+2) v =
      ∑ j, normalSum A (B u) u (l+2) (Y j) := by
    unfold normalSum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : l+2 ≤ i.val
    · rw [ite_eq_left hi, hC _ (Function.update_of_ne (by simp only [ne_eq,Fin.ext_iff];omega) _ _)
        (Function.update_of_ne (by simp only [ne_eq,Fin.ext_iff];omega) _ _), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hy : Y j i = v i := by simp [Y,fillPair,show i.val ≠ l by omega,show i.val ≠ l+1 by omega]
      have hq : fillPair (Function.update v i u) l (R (e j)) (e j) =
          Function.update (Y j) i u := by
        funext t
        by_cases ht : t = i
        · subst t; simp [fillPair,show i.val ≠ l by omega,show i.val ≠ l+1 by omega]
        simp [Function.update_of_ne ht,Y,fillPair]
      rw [ite_eq_left hi,hy,hq]
    · simp [hi]
  have hu (j : ι) : normalSum A (B u) u l (Y j) =
      normalSum A (B u) u (l+2) (Y j) + (B u (R (e j)) * A (fillPair v l u (e j)) +
        B u (e j) * A (fillPair v l (R (e j)) u)) := by
    rw [normalSum_step _ _ _ l (by omega),normalSum_step _ _ _ (l+1) h]
    have h₁ : Function.update (Y j) ⟨l,by omega⟩ u = fillPair v l u (e j) := by
      rw [show Y j = _ from (fill_left v l h (R (e j)) (e j)).symm,
        Function.update_idem,fill_left]
    have h₂ : Function.update (Y j) ⟨l+1,h⟩ u = fillPair v l (R (e j)) u := by
      rw [show Y j = _ from (fill_right v l h (R (e j)) (e j)).symm,
        Function.update_idem,fill_right]
    rw [h₁,h₂,show Y j ⟨l,by omega⟩ = R (e j) by simp [Y,fillPair],
      show Y j ⟨l+1,h⟩ = e j by simp [Y,fillPair]]
    ring
  rw [hout,hC v rfl rfl,Finset.sum_sub_distrib]
  change (∑ j, A (Y j)) - _ = (∑ j, A (Y j)) - (∑ j, normalSum A (B u) u l (Y j)) - _
  simp_rw [hu]
  rw [Finset.sum_add_distrib,normal_pair A B e he R hR v l h u hA]
  ring

end IndexTheory.EvenRank

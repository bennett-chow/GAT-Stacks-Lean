import SelectPair

/-! After alternation each of the k chosen pairs gives the same summand. -/
set_option maxHeartbeats 2800000
noncomputable section
open Bundle DifferentialGeometry Equiv Equiv.Perm
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.EvenRank
variable {d : ℕ}


theorem reindex_signed (ρ : Perm (Fin d)) (f g : Perm (Fin d) → ℝ)
    (h : ∀ τ, sign ρ • f (τ * ρ) = g τ) :
    (∑ τ, sign τ • f τ) = ∑ τ, sign τ • g τ := by
  rw [← Equiv.sum_comp (Equiv.mulRight ρ) (fun τ => sign τ • f τ)]
  apply Finset.sum_congr rfl
  intro τ _
  change sign (τ * ρ) • f (τ * ρ) = _
  rw [map_mul,mul_smul,h]

variable {V : Type*}

def mixedArgs (k : ℕ) (P W : Fin d → V) (τ : Perm (Fin d)) (i : Fin d) :=
  if i.val < 2*k then P (τ i) else W (τ i)

def firstPair [NeZero d] (k : ℕ) (h : 2*k+1 < d) (P W : Fin d → V)
    (u : V) (R : V → V → V) (τ : Perm (Fin d)) :=
  fillPair (mixedArgs (k+1) P W τ) 0 u (R (P (τ 0)) (P (τ ⟨1,by omega⟩)))

theorem same_pair [NeZero d] (k : ℕ) (h : 2*k+1 < d) (P W : Fin d → V)
    (u : V) (R : V → V → V) (A : (Fin d → V) → ℝ) (j : Fin (k+1)) :
    (∑ τ : Perm (Fin d), sign τ • A (firstPair k h P W u R τ)) =
    ∑ τ : Perm (Fin d), sign τ •
      A (selectPair j.val (by omega) u R (mixedArgs (k+1) P W τ)) := by
  apply reindex_signed (turn j.val (by omega)).symm
  intro τ
  rw [sign_symm,turn_sign,one_smul]
  have t0 : (turn j.val (show 2*j.val+1 < d by omega)).symm 0 = ⟨2*j.val,by omega⟩ := by
    ext; rw [turn_back];simp
  have t1 : (turn j.val (show 2*j.val+1 < d by omega)).symm ⟨1,by omega⟩ =
      ⟨2*j.val+1,by omega⟩ := by ext;rw [turn_back];simp
  have hm : mixedArgs (k+1) P W (τ * (turn j.val (by omega)).symm) =
      mixedArgs (k+1) P W τ ∘ (turn j.val (by omega)).symm := by
    funext i
    have ht : ((turn j.val (show 2*j.val+1 < d by omega)).symm i).val < 2*(k+1) ↔
        i.val < 2*(k+1) := by rw [turn_back];split_ifs <;> omega
    simp only [Function.comp_apply,mixedArgs,ht,mul_apply]
  unfold firstPair selectPair
  rw [hm,mul_apply,mul_apply,t0,t1]
  simp [mixedArgs,show 2*j.val < 2*(k+1) by omega, show 2*j.val+1 < 2*(k+1) by omega]
end IndexTheory.EvenRank

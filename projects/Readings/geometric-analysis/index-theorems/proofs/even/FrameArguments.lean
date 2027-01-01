import PairAlternation

/-! Compare the two kinds of differentiated free slots with the mixed forms. -/
set_option maxHeartbeats 2800000
noncomputable section
open Bundle DifferentialGeometry Equiv Equiv.Perm
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.EvenRank
variable {d : ℕ}

variable {V : Type*} [NeZero d]

def frameArgs (k : ℕ) (P W : Fin d → V) (u : V) (τ : Perm (Fin d)) (i : Fin d) :=
  if i.val = 0 then u else if i.val ≤ 2*k then P (τ i) else W (τ i)

def curveArgs (k : ℕ) (P W : Fin d → V) (u : V) (R : V → V → V)
    (t : Fin d) (τ : Perm (Fin d)) :=
  Function.update (frameArgs k P W u τ) t (R (P (τ 0)) (P (τ t)))

theorem shift_vector_args (k : ℕ) (h : 2*k < d) (P W : Fin d → V) (u : V)
    (τ : Perm (Fin d)) :
    mixedArgs k P W (τ * slide 0 k (by omega)) =
      Function.update (frameArgs k P W u τ) 0 (W (τ 0)) ∘ slide 0 k (by omega) := by
  funext t
  simp only [mixedArgs,Function.comp_apply,Function.update_apply,frameArgs,mul_apply]
  by_cases ht : (slide 0 k (show 0+2*k < d by omega)) t = 0
  · have hv := slide_val 0 k (show 0+2*k < d by omega) t
    rw [ht,Fin.val_zero] at hv
    have hi : ¬t.val < 2*k := by split_ifs at hv <;> omega
    simp [ht,hi]
  have hv := slide_val 0 k (show 0+2*k < d by omega) t
  have hn : (slide 0 k (show 0+2*k < d by omega) t).val ≠ 0 :=
    fun he => ht (Fin.ext he)
  simp only [ite_eq_right ht,ite_eq_right hn]
  split_ifs at * <;> first | rfl | contradiction | omega

theorem shift_curve_args (k : ℕ) (h : 2*k+1 < d) (P W : Fin d → V) (u : V)
    (R : V → V → V) (τ : Perm (Fin d)) :
    curveArgs k P W u R ⟨2*k+1,h⟩ (τ * slide 1 k (by omega)) =
    firstPair k h P W u R τ ∘ slide 1 k (by omega) := by
  let ρ := slide 1 k (show 1+2*k < d by omega)
  have h0 : ρ 0 = 0 := by ext;rw [show ρ = _ from rfl,slide_val];simp
  have h1 : ρ ⟨2*k+1,h⟩ = ⟨1,by omega⟩ := by
    ext;unfold ρ;rw [slide_val];simp only;split_ifs <;> omega
  unfold ρ at h0 h1
  funext t
  simp only [curveArgs,Function.update_apply,frameArgs,Function.comp_apply,
    firstPair,fillPair,mixedArgs,mul_apply,h0,h1,Fin.ext_iff,slide_val]
  split_ifs <;> first | rfl | contradiction | omega

theorem swap_curve_args (k : ℕ) (P W : Fin d → V) (u : V) (R : V → V → V)
    (a b : Fin d) (ha : 2*k < a.val) (hb : 2*k < b.val)
    (τ : Perm (Fin d)) :
    curveArgs k P W u R b (τ * swap a b) = curveArgs k P W u R a τ ∘ swap a b := by
  have h₁ : (0 : Fin d) ≠ a := by intro e;subst a;simp at ha
  have h₂ : (0 : Fin d) ≠ b := by intro e;subst b;simp at hb
  funext i
  by_cases h : i = b
  · subst i
    simp [curveArgs,swap_apply_of_ne_of_ne h₁ h₂]
  by_cases h' : i = a
  · subst i
    simp [curveArgs,frameArgs,h,Ne.symm h,Nat.ne_of_gt (show 0 < a.val by omega),
      Nat.ne_of_gt (show 0 < b.val by omega),not_le.mpr ha,not_le.mpr hb]
  simp [curveArgs,Function.update_of_ne h,Function.update_of_ne h',frameArgs,
    swap_apply_of_ne_of_ne h' h]
end IndexTheory.EvenRank

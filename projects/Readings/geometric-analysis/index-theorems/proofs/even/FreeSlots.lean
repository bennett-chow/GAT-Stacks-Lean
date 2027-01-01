import CurvaturePairs
import Mathlib.GroupTheory.Perm.Fin
/-! Permuting free arguments past curvature pairs. -/
set_option maxHeartbeats 2800000
noncomputable section
open Bundle DifferentialGeometry Equiv Equiv.Perm
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.EvenRank
variable {d : ℕ}

def fillPair {V : Type*} (v : Fin d → V) (a : ℕ) (u w : V) (i : Fin d) : V :=
  if i.val = a then u else if i.val = a+1 then w else v i

/-- Move the argument at s past the next 2k arguments. -/
def slide (s : ℕ) : (k : ℕ) → s + 2*k < d → Perm (Fin d)
  | 0, _ => 1
  | k+1, h =>
    let a : Fin d := ⟨s+2*k, by omega⟩
    let b : Fin d := ⟨s+2*k+1, by omega⟩
    let c : Fin d := ⟨s+2*k+2, by omega⟩
    slide s k (by omega) * swap a b * swap b c

theorem slide_sign (s k : ℕ) (h : s + 2*k < d) : sign (slide s k h) = 1 := by
  induction k with
  | zero => simp [slide]
  | succ k ih =>
    rw [slide]
    rw [map_mul,map_mul,ih,sign_swap (by simp),sign_swap (by simp)]
    simp

theorem slide_val (s k : ℕ) (h : s + 2*k < d) (i : Fin d) :
    (slide s k h i).val = if i.val < s then i.val else
      if i.val < s+2*k then i.val+1 else if i.val = s+2*k then s else i.val := by
  induction k generalizing i with
  | zero => simp [slide]; split_ifs <;> omega
  | succ k ih =>
    rw [slide]
    simp only [mul_apply,ih,swap_apply_def,Fin.ext_iff,apply_ite Fin.val]
    split_ifs <;> omega

variable [NeZero d] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem free_swap (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M d)
    (s k : ℕ) (h : s+2*k ≤ d) (x : M) (v : Fin d → TangentSpace I x)
    (i j : Fin d) (hne : i ≠ j) (hi : i.val < s ∨ s+2*k ≤ i.val)
    (hj : j.val < s ∨ s+2*k ≤ j.val) :
    pairedVolume g o s k x (v ∘ swap i j) = -pairedVolume g o s k x v := by
  induction k generalizing v with
  | zero =>
    let : Nontrivial E := Module.nontrivial_of_finrank_pos
      (by rw [o.dimension_eq]; exact Nat.pos_of_ne_zero (NeZero.ne d))
    change metricVolumeForm g o x _ = -metricVolumeForm g o x _
    rw [metricVolumeForm_apply]
    exact (metricVolumeFormAt g o x).map_swap (v := v) hne
  | succ k ih =>
    obtain ⟨b,hb⟩ := exists_orthonormal_basis g x
    have hl : s+2*k+1 < d := by omega
    rw [pairedVolume,dite_eq_left hl,insertCurvature_apply g _ hl _ x b hb,
      insertCurvature_apply g _ hl _ x b hb, ← Finset.sum_neg_distrib]
    have fixed (r : Fin d) (hr : r.val = s+2*k ∨ r.val = s+2*k+1) : swap i j r = r :=
      swap_apply_of_ne_of_ne (by omega) (by omega)
    apply Finset.sum_congr rfl
    intro l _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r _
    have he : fillPair (v ∘ swap i j) (s+2*k) (b r) (b l) =
        fillPair v (s+2*k) (b r) (b l) ∘ swap i j := by
      funext a
      simp only [fillPair,Function.comp_apply,swap_apply_def]
      split_ifs <;> subst_vars <;> first | rfl | omega
    simp only [Function.comp_apply, fixed ⟨_,_⟩ (Or.inl rfl),fixed ⟨_,_⟩ (Or.inr rfl)]
    change pairedVolume g o s k x (fillPair (v ∘ swap i j) (s+2*k) (b r) (b l)) * _ = _
    rw [he, ih (by omega) _ (by omega) (by omega),neg_mul]
    rfl
end IndexTheory.EvenRank

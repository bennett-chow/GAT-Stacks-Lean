import TracePair

/-! The trace of the rank-one projection onto the normal line. -/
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

def normalSum (A : (Fin d → V) → ℝ) (f : V → ℝ) (u : V)
    (l : ℕ) (v : Fin d → V) : ℝ :=
  ∑ i : Fin d, if l ≤ i.val then f (v i) * A (Function.update v i u) else 0

theorem normalSum_step (A : (Fin d → V) → ℝ) (f : V → ℝ) (u : V)
    (l : ℕ) (hl : l < d) (v : Fin d → V) :
    normalSum A f u l v = normalSum A f u (l+1) v +
      f (v ⟨l,hl⟩) * A (Function.update v ⟨l,hl⟩ u) := by
  let t (i : Fin d) := f (v i) * A (Function.update v i u)
  have ht : ∑ i, (if i = (⟨l,hl⟩ : Fin d) then t i else 0) = t ⟨l,hl⟩ := by simp
  unfold normalSum
  change _ = _ + t ⟨l,hl⟩
  rw [← ht,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [t,Fin.ext_iff]
  split_ifs <;> first | omega | simp

variable [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem normalSum_volume (A : V [⋀^Fin d]→L[ℝ] ℝ) (b : Module.Basis (Fin d) ℝ V)
    (f : V →L[ℝ] ℝ) (u : V) (hu : f u = 1) (v : Fin d → V) :
    normalSum A f u 0 v = A v := by
  let L : V →L[ℝ] V := f.smulRight u
  have hv := A.sum_apply_update_eq_sum_basis_mul b L v
  have htr : (∑ i, b.coord i (L (b i))) = 1 := by
    have hh := congrArg f (b.sum_repr u)
    simp only [map_sum,map_smul,smul_eq_mul,hu] at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro i _
    simp [L,Module.Basis.coord_apply,mul_comm]
  rw [htr,one_mul] at hv
  simpa only [normalSum,Nat.zero_le,ite_true,L,ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.map_update_smul,smul_eq_mul] using hv

/-- The two possible positions of the normal both contribute with a minus sign.
This uses the skewness of R for the first one and that of A for the second. -/
theorem normal_pair (A : ContinuousMultilinearMap ℝ (fun _ : Fin d => V) ℝ)
    (B : V →L[ℝ] V →L[ℝ] ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (R : V →L[ℝ] V) (hR : ∀ a b, B (R a) b + B a (R b) = 0)
    (v : Fin d → V) (l : ℕ) (h : l+1 < d) (u : V)
    (hA : A (fillPair v l (R u) u) = - A (fillPair v l u (R u))) :
    (∑ j, (B u (R (e j)) * A (fillPair v l u (e j)) +
      B u (e j) * A (fillPair v l (R (e j)) u))) = -2 * A (fillPair v l u (R u)) := by
  have hs (j : ι) : B u (R (e j)) = -B (R u) (e j) := by linarith [hR u (e j)]
  let L := A.toContinuousLinearMap (Function.update v ⟨l,by omega⟩ u) ⟨l+1,h⟩
  let K := A.toContinuousLinearMap (Function.update v ⟨l+1,h⟩ u) ⟨l,by omega⟩
  have hh := frame_sum B e he L (R u)
  have hh' := frame_sum B e he (K.comp R) u
  simp only [L,ContinuousMultilinearMap.toContinuousLinearMap_apply,fill_right] at hh
  simp only [K,ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.toContinuousLinearMap_apply,
    fill_left] at hh'
  simp_rw [hs,neg_mul]
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,hh,hh',hA]
  ring
end IndexTheory.EvenRank

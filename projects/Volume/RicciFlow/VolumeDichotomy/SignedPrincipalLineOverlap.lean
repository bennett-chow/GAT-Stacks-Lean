/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPrincipalFrameUniqueness
import RicciFlow.VolumeDichotomy.SignedBianchiBlocks

/-! # Overlap of the unoriented top principal line -/
noncomputable section
open Matrix Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem diagonal_repr_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 4) ℝ V) (A : Module.End ℝ V) (d : Fin 4 → ℝ)
    (hd : LinearMap.toMatrix b b A = Matrix.diagonal d) (v : V) (i : Fin 4) :
    b.repr (A v) i = d i * b.repr v i := by
  have h := congrFun (LinearMap.toMatrix_mulVec_repr b b A v) i
  rw [hd] at h
  simpa [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul] using h.symm

/-- At a simple horizontal top eigenvalue the unit top vectors in two ordered
principal frames differ only by sign, including when the top value itself is zero. -/
theorem signed_top_vectors_eq_or_neg (g : SmoothRiemannianMetric I M) (x : M)
    (n : TangentSpace I x) (b c : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (μ ν : Fin 3 → ℝ) (hb : b 0 = n) (hc : c 0 = n)
    (hB : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hC : ∀ i j, g.inner x (c i) (c j) = if i = j then 1 else 0)
    (hm : pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = diagonal μ)
    (hn : pointwiseHorizontalHodgeMatrix g x (fun i => c i.succ) = diagonal ν)
    (hu : μ 1 ≤ μ 2) (hz : μ 2 < μ 0) (hv : ν 1 ≤ ν 2) (hw : ν 2 ≤ ν 0) :
    c 1 = b 1 ∨ c 1 = -(b 1) := by
  have he := signed_principal_frame_eigenvalues_eq g x n b c μ ν hb hc hB hC hm hn hu hz.le hv hw
  subst ν
  let A := signedHorizontalEndomorphism g x n
  let d : Fin 4 → ℝ := Fin.cons 0 μ
  have hmb := signedHorizontalEndomorphism_toMatrix g x n b μ hb hB hm
  have hmc := signedHorizontalEndomorphism_toMatrix g x n c μ hc hC hn
  have hvec : A (c 1) = μ 0 • c 1 := by
    apply c.repr.injective
    ext i
    rw [diagonal_repr_apply c A d hmc]
    by_cases hi : i = 1
    · subst i
      simp [d]
    · simp [Module.Basis.repr_self,hi]
  have h0 : b.repr (c 1) 0 = 0 := by
    have h := congrArg (fun z => g.inner x z (b 0)) (b.sum_repr (c 1))
    simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul,
      hB,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
    rw [h,hb,← hc,hC]
    norm_num
  have hlow (i : Fin 4) (hlt : d i < μ 0) : b.repr (c 1) i = 0 := by
    have h := diagonal_repr_apply b A d hmb (c 1) i
    rw [hvec] at h
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul] at h
    exact (mul_eq_zero.mp (by rw [sub_mul,sub_eq_zero]; exact h :
      (μ 0-d i) * b.repr (c 1) i = 0)).resolve_left (sub_ne_zero.mpr hlt.ne')
  have h₂ := hlow 2 (show d 2 < μ 0 from hu.trans_lt hz)
  have h₃ := hlow 3 (show d 3 < μ 0 from hz)
  let t := b.repr (c 1) 1
  have ht : t • b 1 = c 1 := by
    simpa only [Fin.sum_univ_four,h0,h₂,h₃,zero_smul,zero_add,add_zero,t] using b.sum_repr (c 1)
  have hunit := hC 1 1
  rw [← ht] at hunit
  have hunit' : t*(t*1) = 1 := by
    simpa only [map_smul,_root_.smul_apply,smul_eq_mul,hB,ite_true] using hunit
  rcases (sq_eq_one_iff.mp (show t^2 = 1 by nlinarith only [hunit'])) with h | h
  · left; simpa [h] using ht.symm
  · right; simpa [h] using ht.symm

omit [I.Boundaryless] [T2Space M] in
/-- Equality of the overlap tensors follows even when the chosen local orientations reverse. -/
theorem bianchiLineTensor_eq_of_pointwise_sign (g : SmoothRiemannianMetric I M)
    (n m : SmoothTangentField (I := I) (M := M)) (x : M)
    (h : n x = m x ∨ n x = -(m x)) : bianchiLineTensor g n x = bianchiLineTensor g m x := by
  apply tensor0SSpace_ext 2 x
  intro v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [hv,bianchiLineTensor_apply,bianchiLineTensor_apply]
  rcases h with he | he <;> simp [he]

end RicciFlow.VolumeDichotomy

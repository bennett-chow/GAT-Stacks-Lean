/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# The flat and Nil returns of an orientable torus bundle

The characteristic polynomial controls finite periods. A nontrivial matrix
of trace two is integrally conjugate to a nonzero shear, and negating such
a matrix gives the trace minus two case. The two signs give the same Nil
metric on the covering space in the adapted coordinates.
-/

noncomputable section
open Matrix Finset
namespace RicciFlow.Geometrization.TorusReturnGeometry

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

private theorem quadratic (A : Mat) :
    A ^ 2 = A.trace • A - A.det • (1 : Mat) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- The powers forced by the three integral traces strictly between -2 and 2. -/
theorem finite_trace_powers (A : Mat) (hd : A.det = 1) :
    (A.trace = -1 → A^3 = 1) ∧ (A.trace = 0 → A^4 = 1) ∧
      (A.trace = 1 → A^6 = 1) := by
  have ch := quadratic A
  rw [hd, one_smul] at ch
  constructor
  · intro h
    rw [h, neg_one_smul] at ch
    calc
      A^3 = A * A^2 := by noncomm_ring
      _ = A * (-A-1) := by rw [ch]
      _ = -A^2-A := by noncomm_ring
      _ = 1 := by rw [ch]; abel
  constructor
  · intro h
    rw [h, zero_smul, zero_sub] at ch
    rw [show 4 = 2*2 by decide, pow_mul, ch]
    norm_num
  · intro h
    rw [h, one_smul] at ch
    have cube : A^3 = -1 := calc
      A^3 = A * A^2 := by noncomm_ring
      _ = A * (A-1) := by rw [ch]
      _ = A^2-A := by noncomm_ring
      _ = -1 := by rw [ch]; abel
    rw [show 6 = 3*2 by decide, pow_mul, cube]
    norm_num

private theorem primitive_kernel (B : Mat) (hne : B ≠ 0) (hsq : B * B = 0) :
    ∃ u v : ℤ, IsCoprime u v ∧ B 0 0*u+B 0 1*v = 0 ∧ B 1 0*u+B 1 1*v = 0 := by
  obtain ⟨j,hj⟩ : ∃ j, B 0 j ≠ 0 ∨ B 1 j ≠ 0 := by
    by_contra! h
    apply hne
    ext i j
    fin_cases i
    · exact (h j).1
    · exact (h j).2
  have hg : 0 < Int.gcd (B 0 j) (B 1 j) := by
    by_contra! h
    have hz : Int.gcd (B 0 j) (B 1 j) = 0 := by omega
    rcases Int.gcd_eq_zero_iff.mp hz with ⟨h₀,h₁⟩
    exact hj.elim (fun h => h h₀) (fun h => h h₁)
  obtain ⟨u,v,hgcd,h₀,h₁⟩ := Int.exists_gcd_one hg
  have column (i : Fin 2) : B i 0*u+B i 1*v = 0 := by
    have hmul : (B i 0*u+B i 1*v) * (Int.gcd (B 0 j) (B 1 j):ℤ) = 0 := calc
      _ = B i 0*(u*(Int.gcd (B 0 j) (B 1 j):ℤ)) +
          B i 1*(v*(Int.gcd (B 0 j) (B 1 j):ℤ)) := by ring
      _ = B i 0*(B 0 j)+B i 1*(B 1 j) := by rw [← h₀, ← h₁]
      _ = (B*B) i j := by simp [Matrix.mul_apply, Fin.sum_univ_two]
      _ = 0 := by rw [hsq]; rfl
    exact (mul_eq_zero.mp hmul).resolve_right (by exact_mod_cast hg.ne')
  exact ⟨u,v,Int.isCoprime_iff_gcd_eq_one.mpr hgcd,column 0,column 1⟩

private theorem positive_shear (A : Mat) (hd : A.det = 1) (ht : A.trace = 2) (hne : A ≠ 1) :
    ∃ (P : Mat) (n : ℤ), P.det = 1 ∧ n ≠ 0 ∧ A*P = P * !![1,n;0,1] := by
  let B := A-1
  have hB : B ≠ 0 := sub_ne_zero.mpr hne
  have hs : B*B = 0 := by
    have e := quadratic A
    rw [hd,ht,one_smul] at e
    change (A-1)*(A-1) = 0
    calc
      _ = A^2 - (A+A) + 1 := by noncomm_ring
      _ = 0 := by rw [e, two_zsmul]; abel
  obtain ⟨u,v,⟨s,t,hbez⟩,h₀,h₁⟩ := primitive_kernel B hB hs
  let P : Mat := !![u,-t;v,s]
  let Q : Mat := !![s,t;-v,u]
  have hP : P.det = 1 := by
    simp [P, Matrix.det_fin_two]
    linarith only [hbez]
  have hPQ : P*Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P,Q,Matrix.mul_apply,Fin.sum_univ_two] <;>
      linarith only [hbez]
  have hQP : Q*P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P,Q,Matrix.mul_apply,Fin.sum_univ_two] <;>
      linarith only [hbez]
  let C := Q*(B*P)
  have first (i : Fin 2) : (B*P) i 0 = 0 := by
    fin_cases i
    · simpa [P, Matrix.mul_apply, Fin.sum_univ_two] using h₀
    · simpa [P, Matrix.mul_apply, Fin.sum_univ_two] using h₁
  have first' (i : Fin 2) : C i 0 = 0 := by
    simp [C, Matrix.mul_apply, first]
  have htrace : C.trace = 0 := by
    rw [show C.trace = (P*Q*B).trace from (Matrix.trace_mul_cycle' Q B P).trans
      (by rw [Matrix.mul_assoc])]
    simp [hPQ, B, ht]
  have last : C 1 1 = 0 := by simpa [Matrix.trace_fin_two, first'] using htrace
  have hPC : P*C=B*P := by rw [show P*C = (P*Q)*(B*P) from (Matrix.mul_assoc ..).symm,hPQ,one_mul]
  have hC : C = !![0,C 0 1;0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [first',last]
  have hn : C 0 1 ≠ 0 := by
    intro hz
    have Czero : C = 0 := by rw [hC,hz]; decide
    apply hB
    calc
      B = (B*P)*Q := by rw [Matrix.mul_assoc,hPQ,mul_one]
      _ = 0 := by rw [← hPC, Czero, mul_zero, zero_mul]
  refine ⟨P,C 0 1,hP,hn, ?_⟩
  have form : (1:Mat)+C = !![1,C 0 1;0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [first', last]
  calc
    A*P = P+B*P := by dsimp [B]; noncomm_ring
    _ = P*(1+C) := by rw [mul_add,mul_one,hPC]
    _ = _ := by rw [form]

/-- An actual positive or negative repeated eigenvalue yields a nonzero
integral shear in a determinant-one lattice basis, with the indicated sign. -/
theorem signed_shear_basis (A : Mat) (hd : A.det = 1) :
    (A.trace = 2 → A ≠ 1 →
      ∃ (P : Mat) (n : ℤ), P.det = 1 ∧ n ≠ 0 ∧ A*P = P * !![1,n;0,1]) ∧
    (A.trace = -2 → A ≠ -1 →
      ∃ (P : Mat) (n : ℤ), P.det = 1 ∧ n ≠ 0 ∧ A*P = P * (- !![1,n;0,1])) := by
  refine ⟨positive_shear A hd, ?_⟩
  intro ht hn
  have detneg : (-A).det = 1 := by simpa [Matrix.det_fin_two] using hd
  have notId : -A ≠ 1 := fun h => hn (neg_eq_iff_eq_neg.mp h)
  obtain ⟨P,n,hP,he,h⟩ := positive_shear (-A) detneg (by simp [ht]) notId
  refine ⟨P,n,hP,he, ?_⟩
  rw [mul_neg]
  simpa only [neg_mul, neg_neg] using congrArg Neg.neg h


abbrev RealMat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Plane := Fin 2 → ℝ

/-- The quadratic form obtained by adding the Euclidean squares along one period. -/
def flatSquare (A : RealMat) (m : ℕ) (v : Plane) : ℝ :=
  ∑ j ∈ range m, ((((A^j) *ᵥ v) 0)^2 + (((A^j) *ᵥ v) 1)^2)

/-- The finite-orbit form is positive on nonzero vectors, and the original
period map preserves it even for a nonorthogonal choice of lattice basis. -/
theorem finite_return_flat (A : RealMat) (m : ℕ) (hm : 0 < m) (hA : A ^ m = 1) :
    (∀ v : Plane, v ≠ 0 → 0 < flatSquare A m v) ∧
      ∀ v : Plane, flatSquare A m (A *ᵥ v) = flatSquare A m v := by
  constructor
  · intro v hv
    have hzero : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! hz
      apply hv
      funext i
      fin_cases i
      · exact hz.1
      · exact hz.2
    have hp : 0 < v 0 ^2 + v 1 ^2 := by
      rcases hzero with h | h
      · linarith [sq_pos_of_ne_zero h, sq_nonneg (v 1)]
      · linarith [sq_pos_of_ne_zero h, sq_nonneg (v 0)]
    let f (j : ℕ) := (((A^j) *ᵥ v) 0)^2 + (((A^j) *ᵥ v) 1)^2
    have hle : f 0 ≤ ∑ j ∈ range m, f j :=
      single_le_sum (fun j _ => by dsimp [f]; positivity) (mem_range.mpr hm)
    exact hp.trans_le (by simpa [f, flatSquare] using hle)
  · intro v
    let f (j : ℕ) := (((A^j) *ᵥ v) 0)^2 + (((A^j) *ᵥ v) 1)^2
    have period : f m = f 0 := by simp [f,hA]
    have sum := (sum_range_succ' f m).symm.trans (sum_range_succ f m)
    calc
      flatSquare A m (A *ᵥ v) = ∑ j ∈ range m, f (j+1) := by
        simp only [flatSquare, f, mulVec_mulVec, pow_succ]
      _ = flatSquare A m v := by
        change _ = ∑ j ∈ range m, f j
        linarith [sum]

abbrev Space := ℝ × ℝ × ℝ

/-- Position is (s,y,z), with s the coordinate covering the base circle. -/
def shearLinear (n σ : ℝ) : Space →L[ℝ] Space :=
  let s := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let yz := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp yz
  let z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp yz
  s.prod ((σ • y).prod (σ • (z + n • y)))

/-- The actual affine change of lift at the mapping-torus seam. -/
def shearPeriod (n σ : ℝ) (x : Space) : Space := shearLinear n σ x + (-1,0,0)

/-- The Nil scalar product at height s in these covering coordinates. -/
def nilForm (n s : ℝ) (v w : Space) : ℝ :=
  n^2*v.1*w.1 + v.2.1*w.2.1 + (v.2.2+n*s*v.2.1)*(w.2.2+n*s*w.2.1)

/-- Both signs of the monodromy preserve the full bilinear metric. The
linear map used on the vectors is the actual derivative of the deck change. -/
theorem signed_nil_isometry (n σ : ℝ) (hσ : σ ^ 2 = 1) (x : Space) :
    HasFDerivAt (shearPeriod n σ) (shearLinear n σ) x ∧
      ∀ v w, nilForm n (shearPeriod n σ x).1 (shearLinear n σ v) (shearLinear n σ w) =
        nilForm n x.1 v w := by
  constructor
  · exact (shearLinear n σ).hasFDerivAt.add_const _
  · intro v w
    change n^2*v.1*w.1 + (σ*v.2.1)*(σ*w.2.1) +
        (σ*(v.2.2+n*v.2.1)+n*(x.1+(-1))*(σ*v.2.1)) *
        (σ*(w.2.2+n*w.2.1)+n*(x.1+(-1))*(σ*w.2.1)) = _
    unfold nilForm
    linear_combination
      (v.2.1*w.2.1 + (v.2.2+n*x.1*v.2.1)*(w.2.2+n*x.1*w.2.1))*hσ

/-- A nonzero shear makes the Nil form positive definite; the coordinate
change X=-ns, Y=y, Z=z identifies it with the standard Heisenberg metric. -/
theorem nilForm_positive {n : ℝ} (hn : n ≠ 0) (s : ℝ) {v : Space} (hv : v ≠ 0) :
    0 < nilForm n s v v := by
  have hparts : n^2*v.1*v.1 = (n*v.1)^2 := by ring
  unfold nilForm
  rw [hparts]
  by_contra! h
  have hz : n*v.1 = 0 := by
    nlinarith [sq_nonneg (n*v.1), sq_nonneg v.2.1, sq_nonneg (v.2.2+n*s*v.2.1)]
  have hy : v.2.1 = 0 := by
    nlinarith [sq_nonneg (n*v.1), sq_nonneg v.2.1, sq_nonneg (v.2.2+n*s*v.2.1)]
  have hw : v.2.2+n*s*v.2.1 = 0 := by
    nlinarith [sq_nonneg (n*v.1), sq_nonneg v.2.1, sq_nonneg (v.2.2+n*s*v.2.1)]
  apply hv
  exact Prod.ext ((mul_eq_zero.mp hz).resolve_left hn) (Prod.ext hy (by simpa [hy] using hw))

end RicciFlow.Geometrization.TorusReturnGeometry

#print axioms RicciFlow.Geometrization.TorusReturnGeometry.finite_trace_powers
#print axioms RicciFlow.Geometrization.TorusReturnGeometry.signed_shear_basis
#print axioms RicciFlow.Geometrization.TorusReturnGeometry.finite_return_flat
#print axioms RicciFlow.Geometrization.TorusReturnGeometry.signed_nil_isometry
#print axioms RicciFlow.Geometrization.TorusReturnGeometry.nilForm_positive

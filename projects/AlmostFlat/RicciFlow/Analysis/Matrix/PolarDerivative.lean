/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.PolarDecomposition
import RicciFlow.Analysis.Matrix.LyapunovEstimate
/-! # The differential estimate for orthogonal polar decomposition

Differentiating orthogonality and the symmetry of `Uᵀ * A` gives the exact
Lyapunov equation for `Uᵀ * Dpolar_A(E)`. The spectral Lyapunov estimate then
proves the sharp Frobenius bound `μ⁻¹ * frobeniusNorm E` whenever
`μ • 1 ≤ sqrt (Aᴴ * A)` and `μ > 0`.

The differential is the actual Fréchet derivative of the canonical `polarFactor`.
Calculus uses the Euclidean operator norm; the estimated Frobenius norm is named
explicitly. The lower-bound formulation also handles dimension zero without
choosing a smallest element of an empty list of singular values.
-/

open scoped Matrix.Norms.L2Operator MatrixOrder Topology ContDiff
open Filter Matrix
namespace Matrix
variable {n : Type*}

section Transpose

variable [Finite n]

private noncomputable def transposeCLE : Matrix n n ℝ ≃L[ℝ] Matrix n n ℝ := by
  letI := Fintype.ofFinite n
  exact (transposeLinearEquiv n n ℝ ℝ).toContinuousLinearEquiv

private theorem fderiv_transpose_apply {f : Matrix n n ℝ → Matrix n n ℝ} {A : Matrix n n ℝ}
    (hf : DifferentiableAt ℝ f A) (E : Matrix n n ℝ) :
    fderiv ℝ (fun B => (f B)ᵀ) A E = (fderiv ℝ f A E)ᵀ := by
  classical
  let := Fintype.ofFinite n
  exact congrArg (fun D : Matrix n n ℝ →L[ℝ] Matrix n n ℝ => D E)
    (((transposeCLE (n := n)).hasFDerivAt.comp A hf.hasFDerivAt).fderiv)

private theorem differentiableAt_transpose_comp {f : Matrix n n ℝ → Matrix n n ℝ}
    {A : Matrix n n ℝ} (hf : DifferentiableAt ℝ f A) :
    DifferentiableAt ℝ (fun B => (f B)ᵀ) A := by
  classical
  let := Fintype.ofFinite n
  exact ((transposeCLE (n := n)).hasFDerivAt.comp A hf.hasFDerivAt).differentiableAt

end Transpose

variable [Fintype n] [DecidableEq n]

/-- The derivative of the canonical polar factor satisfies the Sylvester equation
obtained by differentiating orthogonality and the symmetric polar factor. -/
theorem lyapunov_fderiv_polarFactor {A : Matrix n n ℝ} (hA : IsUnit A) (E : Matrix n n ℝ) :
    let U := polarFactor A
    let P := CFC.sqrt (Aᴴ * A)
    let V := fderiv ℝ (polarFactor : Matrix n n ℝ → Matrix n n ℝ) A E
    lyapunov P (Uᵀ * V) = Uᵀ * E - Eᵀ * U := by
  dsimp only
  let U := polarFactor A
  let P := CFC.sqrt (Aᴴ * A)
  let V := fderiv ℝ (polarFactor : Matrix n n ℝ → Matrix n n ℝ) A E
  have hd : DifferentiableAt ℝ (polarFactor : Matrix n n ℝ → Matrix n n ℝ) A :=
    (contDiffAt_polarFactor hA).differentiableAt (by simp)
  have hdt := differentiableAt_transpose_comp hd
  have hunit : ∀ᶠ B in 𝓝 A, IsUnit B := Units.isOpen.mem_nhds hA
  have horth : Uᵀ * U = 1 :=
    (mem_orthogonalGroup_iff' n ℝ).mp (polarFactor_mem_orthogonalGroup hA)
  have hfac : U * P = A := polarFactor_mul_sqrt hA
  have hP : Pᵀ = P := by
    have hp := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))).isHermitian.eq
    dsimp only [P]
    simpa only [conjTranspose_eq_transpose_of_trivial] using hp
  have hskew : Vᵀ * U + Uᵀ * V = 0 := by
    have heq : (fun B : Matrix n n ℝ => (polarFactor B)ᵀ * polarFactor B)
        =ᶠ[𝓝 A] (fun _ => (1 : Matrix n n ℝ)) := by
      filter_upwards [hunit] with B hB
      exact (mem_orthogonalGroup_iff' n ℝ).mp (polarFactor_mem_orthogonalGroup hB)
    have he := congrArg (fun D : Matrix n n ℝ →L[ℝ] Matrix n n ℝ => D E) heq.fderiv_eq
    rw [fderiv_fun_mul' hdt hd, fderiv_const_apply] at he
    simpa only [_root_.add_apply, _root_.smul_apply,
      _root_.zero_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      fderiv_transpose_apply hd, add_comm] using he
  let G : Matrix n n ℝ → Matrix n n ℝ := fun B => (polarFactor B)ᵀ * B
  have hdG : DifferentiableAt ℝ G A := hdt.mul differentiableAt_id
  have hGs : (fun B => (G B)ᵀ) =ᶠ[𝓝 A] G := by
    filter_upwards [hunit] with B hB
    have hBo := (mem_orthogonalGroup_iff' n ℝ).mp (polarFactor_mem_orthogonalGroup hB)
    have hBf := polarFactor_mul_sqrt hB
    have hp := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Bᴴ * B))).isHermitian.eq
    have hG : G B = CFC.sqrt (Bᴴ * B) := by
      dsimp only [G]
      conv_lhs => arg 2; rw [← hBf]
      rw [← mul_assoc, hBo, one_mul]
    rw [hG]
    simpa only [conjTranspose_eq_transpose_of_trivial] using hp
  have hsym : (Vᵀ * A + Uᵀ * E)ᵀ = Vᵀ * A + Uᵀ * E := by
    have he := congrArg (fun D : Matrix n n ℝ →L[ℝ] Matrix n n ℝ => D E) hGs.fderiv_eq
    rw [fderiv_transpose_apply hdG] at he
    dsimp only [G] at he
    have hid : DifferentiableAt ℝ (fun B : Matrix n n ℝ => B) A := differentiableAt_id
    rw [fderiv_fun_mul' hdt hid] at he
    simpa only [_root_.add_apply, _root_.smul_apply,
      fderiv_fun_id, ContinuousLinearMap.id_apply, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      fderiv_transpose_apply hd, add_comm] using he
  change P * (Uᵀ * V) + (Uᵀ * V) * P = Uᵀ * E - Eᵀ * U
  have hs : Vᵀ * U = -(Uᵀ * V) := eq_neg_of_add_eq_zero_left hskew
  rw [← hfac] at hsym
  simp only [transpose_add, transpose_mul, transpose_transpose, hP] at hsym
  simp only [mul_assoc, ← mul_assoc Vᵀ U, hs, neg_mul] at hsym
  have hs' : P * (Uᵀ * V) + Eᵀ * U = -((Uᵀ * V) * P) + Uᵀ * E := by
    simpa only [mul_assoc] using hsym
  apply eq_sub_iff_add_eq.mpr
  calc
    (P * (Uᵀ * V) + (Uᵀ * V) * P) + Eᵀ * U =
        (P * (Uᵀ * V) + Eᵀ * U) + (Uᵀ * V) * P := by abel
    _ = (-((Uᵀ * V) * P) + Uᵀ * E) + (Uᵀ * V) * P := by rw [hs']
    _ = Uᵀ * E := by abel
/-- The sharp Frobenius derivative bound for the canonical orthogonal polar map.
The Loewner lower bound on the positive square root is precisely a lower bound
on every singular value of `A`. -/
theorem frobeniusNorm_fderiv_polarFactor_le {A : Matrix n n ℝ} (hA : IsUnit A)
    {μ : ℝ} (hμ : 0 < μ) (hbound : μ • (1 : Matrix n n ℝ) ≤ CFC.sqrt (Aᴴ * A))
    (E : Matrix n n ℝ) :
    frobeniusNorm (fderiv ℝ (polarFactor : Matrix n n ℝ → Matrix n n ℝ) A E) ≤
      μ⁻¹ * frobeniusNorm E := by
  let U := polarFactor A
  let P := CFC.sqrt (Aᴴ * A)
  let V := fderiv ℝ (polarFactor : Matrix n n ℝ → Matrix n n ℝ) A E
  have hgram : (Aᴴ * A).PosDef :=
    PosDef.conjTranspose_mul_self A (mulVec_injective_of_isUnit hA)
  have hP : P.PosDef := isStrictlyPositive_iff_posDef.mp
    (IsStrictlyPositive.sqrt _ hgram.isStrictlyPositive)
  have hUU : U * Uᵀ = 1 :=
    (mem_orthogonalGroup_iff n ℝ).mp (polarFactor_mem_orthogonalGroup hA)
  have hUt : Uᵀᵀ * Uᵀ = 1 := by simpa only [transpose_transpose] using hUU
  have hcoerce := hP.frobeniusNorm_lyapunov_lower_bound hμ hbound (Uᵀ * V)
  have heq := lyapunov_fderiv_polarFactor hA E
  change lyapunov P (Uᵀ * V) = Uᵀ * E - Eᵀ * U at heq
  rw [heq, frobeniusNorm_orthogonal_mul hUt] at hcoerce
  have hnorm : frobeniusNorm (Uᵀ * E - Eᵀ * U) ≤ 2 * frobeniusNorm E := by
    calc
      frobeniusNorm (Uᵀ * E - Eᵀ * U) ≤
          frobeniusNorm (Uᵀ * E) + frobeniusNorm (Eᵀ * U) := frobeniusNorm_sub_le _ _
      _ = 2 * frobeniusNorm E := by
        rw [frobeniusNorm_orthogonal_mul hUt, frobeniusNorm_mul_orthogonal hUU,
          frobeniusNorm_transpose, two_mul]
  change frobeniusNorm V ≤ μ⁻¹ * frobeniusNorm E
  calc
    frobeniusNorm V ≤ frobeniusNorm E / μ := (le_div_iff₀ hμ).mpr (by
      nlinarith only [hcoerce.trans hnorm])
    _ = μ⁻¹ * frobeniusNorm E := by rw [div_eq_mul_inv, mul_comm]

open scoped Matrix.Norms.Frobenius in
/-- The operator norm of the polar derivative, with Frobenius norms on both
its source and target, is bounded by the reciprocal singular-value lower bound. -/
theorem frobeniusOpNorm_fderiv_polarFactor_le {A : Matrix n n ℝ} (hA : IsUnit A)
    {μ : ℝ} (hμ : 0 < μ) (hbound : μ • (1 : Matrix n n ℝ) ≤ CFC.sqrt (Aᴴ * A)) :
    ContinuousLinearMap.opNorm
      (fderiv ℝ (polarFactor : Matrix n n ℝ → Matrix n n ℝ) A) ≤ μ⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hμ.le)
  intro E
  exact frobeniusNorm_fderiv_polarFactor_le hA hμ hbound E

end Matrix

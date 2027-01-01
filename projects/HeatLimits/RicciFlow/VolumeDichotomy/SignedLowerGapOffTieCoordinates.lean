/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedLowerEigenpairGerm
import RicciFlow.VolumeDichotomy.SignedLowerBlockInvariant

/-! # The actual lower gap in a smooth simple-spectrum eigenframe -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Filter Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private theorem trace_conjugation (B U : Mat) (hU : Uᵀ * U = 1) :
    Matrix.trace (U * B * Uᵀ) = Matrix.trace B := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]

/-- Orthogonal basis changes preserve the actual projector-defined lower gap. -/
theorem lowerBlockSquaredGap_conjugate (A U : Mat)
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) :
    lowerBlockSquaredGap (U * A * Uᵀ) = lowerBlockSquaredGap A := by
  have hP : lowerPlaneProjection (U * A * Uᵀ) = U * lowerPlaneProjection A * Uᵀ := by
    unfold lowerPlaneProjection
    rw [topLineProjection_conjugate U A hU hU']
    simp [Matrix.mul_sub, Matrix.sub_mul, hU']
  have sandwich (B C : Mat) : (U * B * Uᵀ) * (U * C * Uᵀ) = U * (B * C) * Uᵀ := by
    calc
      _ = U * B * (Uᵀ * U) * C * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hB : lowerPlaneProjection (U * A * Uᵀ) * (U * A * Uᵀ) *
      lowerPlaneProjection (U * A * Uᵀ) =
      U * (lowerPlaneProjection A * A * lowerPlaneProjection A) * Uᵀ := by
    rw [hP, sandwich, sandwich]
  have hC : traceFreeLowerBlock (U * A * Uᵀ) = U * traceFreeLowerBlock A * Uᵀ := by
    dsimp only [traceFreeLowerBlock]
    rw [hB, trace_conjugation _ _ hU, hP]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  unfold lowerBlockSquaredGap
  rw [hC, trace_square_conjugation _ U Uᵀ hU]

/-- In any orthonormal principal basis the invariant is exactly the square of
the lower eigenvalue gap, including a lower tie. -/
theorem lowerBlockSquaredGap_of_orthogonal_diagonalization
    (A U : Mat) (w u z : ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hA : A = U * Matrix.diagonal ![w, u, z] * Uᵀ) (hu : u < w) (hz : z < w) :
    lowerBlockSquaredGap A = (z-u) ^ 2 := by
  rw [hA, lowerBlockSquaredGap_conjugate _ U hU hU',
    lowerBlockSquaredGap_diagonal_of_lt hu hz]

/-- Coordinate-free input matrix at an ordered principal center. -/
theorem lowerBlockSquaredGap_at_ordered_diagonal (A : Mat) (μ : Fin 3 → ℝ)
    (hdiag : A = Matrix.diagonal μ) (h12 : μ 1 < μ 2) (h20 : μ 2 < μ 0) :
    lowerBlockSquaredGap A = (μ 2 - μ 1) ^ 2 := by
  have hμ : μ = ![μ 0, μ 1, μ 2] := by ext i; fin_cases i <;> rfl
  calc
    _ = lowerBlockSquaredGap (Matrix.diagonal ![μ 0, μ 1, μ 2]) :=
      congrArg lowerBlockSquaredGap (hdiag.trans (congrArg Matrix.diagonal hμ))
    _ = _ := lowerBlockSquaredGap_diagonal_of_lt (h12.trans h20) h20

theorem unregularizedLowerBlockGap_at_ordered_diagonal (A : Mat) (μ : Fin 3 → ℝ)
    (hdiag : A = Matrix.diagonal μ) (h12 : μ 1 < μ 2) (h20 : μ 2 < μ 0) :
    regularizedLowerBlockGap 0 A = μ 2 - μ 1 := by
  unfold regularizedLowerBlockGap
  rw [lowerBlockSquaredGap_at_ordered_diagonal A μ hdiag h12 h20]
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs,
    abs_of_pos (sub_pos.mpr h12)]

/-- Normalization of the constructed isolated-slot eigenpair introduces no
extra eigenvalue or eigencurve input. -/
theorem exists_smooth_unit_simple_eigenpair_germ
    {A : ℝ → Mat} {t : ℝ} {μ : Fin 3 → ℝ} (k : Fin 3)
    (hA : ContDiffAt ℝ ∞ A t) (hdiag : A t = Matrix.diagonal μ)
    (hsimple : ∀ j, j ≠ k → μ j ≠ μ k) :
    ∃ (v : ℝ → Fin 3 → ℝ) (w : ℝ → ℝ),
      (∀ j, ContDiffAt ℝ ∞ (fun s => v s j) t) ∧ ContDiffAt ℝ ∞ w t ∧
      v t = (fun j => if j = k then 1 else 0) ∧ w t = μ k ∧
      ∀ᶠ s in 𝓝 t, (∑ j, (v s j) ^ 2) = 1 ∧ A s *ᵥ v s = w s • v s := by
  classical
  obtain ⟨v,w,hv,hw,hv0,hw0,he⟩ :=
    exists_smooth_simple_eigenpair_germ k hA hdiag hsimple
  let q := fun s => ∑ j, (v s j) ^ 2
  let d := fun s => Real.sqrt (q s)
  let u := fun s j => v s j / d s
  have hq : ContDiffAt ℝ ∞ q t := by
    apply ContDiffAt.sum
    intro j _
    exact (hv j).pow 2
  have hq0 : q t = 1 := by simp [q, hv0]
  have hd : ContDiffAt ℝ ∞ d t :=
    (Real.contDiffAt_sqrt (show q t ≠ 0 by rw [hq0]; norm_num)).comp t hq
  have hd0 : d t = 1 := by simp [d, hq0]
  have hu (j) : ContDiffAt ℝ ∞ (fun s => u s j) t :=
    (hv j).div hd (by rw [hd0]; norm_num)
  have hu0 : u t = (fun j => if j = k then 1 else 0) := by
    funext j
    simp [u, hd0, hv0]
  refine ⟨u,w,hu,hw,hu0,hw0,?_⟩
  filter_upwards [he, hd.continuousAt.eventually_ne
    (show d t ≠ 0 by rw [hd0]; norm_num)] with s hs hds
  refine ⟨?_, ?_⟩
  · have hsq : d s ^ 2 = q s := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (v s j))
    change (∑ j, (v s j / d s) ^ 2) = 1
    simp only [div_pow, ← Finset.sum_div]
    change q s / d s ^ 2 = 1
    rw [← hsq]
    exact div_self (pow_ne_zero 2 hds)
  · have hu' : u s = (d s)⁻¹ • v s := by
      funext j
      simp [u, div_eq_mul_inv, mul_comm]
    rw [hu', Matrix.mulVec_smul, hs.2]
    simp only [smul_smul, mul_comm]

private theorem ordered_three_distinct (μ : Fin 3 → ℝ)
    (h12 : μ 1 < μ 2) (h20 : μ 2 < μ 0) (i j : Fin 3) (hij : i ≠ j) :
    μ i ≠ μ j := by
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

private theorem eigenvectors_dot_zero {A : Mat} (hA : Aᵀ = A)
    {v u : Fin 3 → ℝ} {a b : ℝ} (hv : A *ᵥ v = a • v) (hu : A *ᵥ u = b • u)
    (hab : a ≠ b) : v ⬝ᵥ u = 0 := by
  have hd := Matrix.dotProduct_transpose_mulVec A v u
  rw [hA, hu, hv, dotProduct_smul, dotProduct_smul, dotProduct_comm u v] at hd
  have hz : (a-b) * (v ⬝ᵥ u) = 0 := by
    change b * (v ⬝ᵥ u) = a * (v ⬝ᵥ u) at hd
    linarith
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab)

/-- An actual unit eigenframe identifies the projector-defined invariant.
No independently postulated lower eigenvalue function occurs in this identity. -/
theorem lowerBlockSquaredGap_of_unit_eigenframe
    (A : Mat) (hA : Aᵀ = A) (μ : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ)
    (hunit : ∀ k, ∑ j, (v k j) ^ 2 = 1) (he : ∀ k, A *ᵥ v k = μ k • v k)
    (h12 : μ 1 < μ 2) (h20 : μ 2 < μ 0) :
    lowerBlockSquaredGap A = (μ 2 - μ 1) ^ 2 := by
  let U : Mat := fun i j => v j i
  have hU : Uᵀ * U = 1 := by
    ext i j
    change v i ⬝ᵥ v j = if i = j then 1 else 0
    by_cases hij : i = j
    · subst j
      simpa [dotProduct, pow_two] using hunit i
    · rw [eigenvectors_dot_zero hA (he i) (he j)
        (ordered_three_distinct μ h12 h20 i j hij)]
      simp [hij]
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hprod : A * U = U * Matrix.diagonal μ := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hj := congrFun (he j) i
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul, U, mul_comm]
      using hj
  have hdiag : A = U * Matrix.diagonal μ * Uᵀ := by
    calc
      A = A * (U * Uᵀ) := by rw [hU', Matrix.mul_one]
      _ = (A * U) * Uᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hprod]
  have hμ : μ = ![μ 0, μ 1, μ 2] := by ext i; fin_cases i <;> rfl
  have hdiag' : A = U * Matrix.diagonal ![μ 0, μ 1, μ 2] * Uᵀ := by
    simpa only [← hμ] using hdiag
  exact lowerBlockSquaredGap_of_orthogonal_diagonalization A U (μ 0) (μ 1) (μ 2)
    hU hU' hdiag' (h12.trans h20) h20

/-- Smooth unit eigenframes, lower eigenvalue branches, and the exact actual
invariant-gap germ are constructed together on a simple-spectrum patch. -/
theorem exists_smooth_lower_gap_eigenframe_germ
    {A : ℝ → Mat} {t : ℝ} {μ : Fin 3 → ℝ}
    (hA : ContDiffAt ℝ ∞ A t) (hsym : ∀ s, (A s)ᵀ = A s)
    (hdiag : A t = Matrix.diagonal μ) (h12 : μ 1 < μ 2) (h20 : μ 2 < μ 0) :
    ∃ (v : Fin 3 → ℝ → Fin 3 → ℝ) (lam : Fin 3 → ℝ → ℝ),
      (∀ k j, ContDiffAt ℝ ∞ (fun s => v k s j) t) ∧
      (∀ k, ContDiffAt ℝ ∞ (lam k) t) ∧
      (∀ k, v k t = fun j => if j = k then 1 else 0) ∧ (∀ k, lam k t = μ k) ∧
      ∀ᶠ s in 𝓝 t, lam 1 s < lam 2 s ∧ lam 2 s < lam 0 s ∧
        (∀ k, (∑ j, (v k s j) ^ 2) = 1 ∧ A s *ᵥ v k s = lam k s • v k s) ∧
        lowerBlockSquaredGap (A s) = (lam 2 s - lam 1 s) ^ 2 ∧
        regularizedLowerBlockGap 0 (A s) = lam 2 s - lam 1 s := by
  classical
  have hbranches (k : Fin 3) := exists_smooth_unit_simple_eigenpair_germ k hA hdiag
    (fun j hj => ordered_three_distinct μ h12 h20 j k hj)
  choose v lam hv hlam hv0 hlam0 he using hbranches
  have hnear12 : ∀ᶠ s in 𝓝 t, lam 1 s < lam 2 s :=
    (hlam 1).continuousAt.eventually_lt (hlam 2).continuousAt
      (by simpa only [hlam0] using h12)
  have hnear20 : ∀ᶠ s in 𝓝 t, lam 2 s < lam 0 s :=
    (hlam 2).continuousAt.eventually_lt (hlam 0).continuousAt
      (by simpa only [hlam0] using h20)
  refine ⟨v,lam,hv,hlam,hv0,hlam0,?_⟩
  filter_upwards [Filter.eventually_all.mpr he, hnear12, hnear20] with s hs h12s h20s
  have hgap := lowerBlockSquaredGap_of_unit_eigenframe (A s) (hsym s)
    (fun k => lam k s) (fun k => v k s) (fun k => (hs k).1) (fun k => (hs k).2) h12s h20s
  refine ⟨h12s,h20s,hs,hgap,?_⟩
  unfold regularizedLowerBlockGap
  rw [hgap]
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs,
    abs_of_pos (sub_pos.mpr h12s)]

end RicciFlow.VolumeDichotomy

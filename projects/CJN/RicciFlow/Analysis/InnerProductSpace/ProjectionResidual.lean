/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.InnerProductSpace.FrameAlignment

/-! Actual projection residuals of averaged orthonormal fields.
The residual Gram identity proves the diagonal-to-full cross-Gram estimate.
A positive deficit gives a canonical extra averaged orthonormal direction.
The fields may live in varying inner product fibers. This is the algebraic
part of the extra-direction argument in CJN `sl:2`; no geometric symmetry
conclusion is asserted. -/

noncomputable section

open Finset MeasureTheory Matrix
namespace InnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]

/-- The residual pairing is the difference of the original Gram pairing
and the actual projection row pairing. Integrability is derived. -/
theorem integral_inner_projection_residual {k l : ℕ}
    (u : Fin l → ∀ x, V x) (v : Fin k → ∀ x, V x)
    (hu : ∀ i j, Integrable (fun x => inner ℝ (u i x) (u j x)) μ)
    (hv : ∀ i j, Integrable (fun x => inner ℝ (v i x) (v j x)) μ)
    (huv : ∀ i j, Integrable (fun x => inner ℝ (u i x) (v j x)) μ)
    (hvorth : ∀ i j, (∫ x, inner ℝ (v i x) (v j x) ∂μ) = if i = j then 1 else 0) :
    let A := fun i j => ∫ x, inner ℝ (u i x) (v j x) ∂μ
    let r := fun i x => u i x - ∑ j, A i j • v j x
    ∀ i j, Integrable (fun x => inner ℝ (r i x) (r j x)) μ ∧
      (∫ x, inner ℝ (r i x) (r j x) ∂μ) =
        (∫ x, inner ℝ (u i x) (u j x) ∂μ) - ∑ b, A i b * A j b := by
  dsimp only
  let A := fun i j => ∫ x, inner ℝ (u i x) (v j x) ∂μ
  let r := fun i x => u i x - ∑ j, A i j • v j x
  intro i j
  have hleft : Integrable (fun x => ∑ b, A j b * inner ℝ (u i x) (v b x)) μ :=
    integrable_finsetSum _ (fun b _ => (huv i b).const_mul (A j b))
  have hright : Integrable (fun x => ∑ a, A i a * inner ℝ (u j x) (v a x)) μ :=
    integrable_finsetSum _ (fun a _ => (huv j a).const_mul (A i a))
  have hquad : Integrable (fun x => ∑ a, ∑ b,
      A i a * (A j b * inner ℝ (v a x) (v b x))) μ :=
    integrable_finsetSum _ (fun a _ => integrable_finsetSum _
      (fun b _ => ((hv a b).const_mul (A j b)).const_mul (A i a)))
  have hd1 : Integrable (fun x => inner ℝ (u i x) (u j x) -
      ∑ b, A j b * inner ℝ (u i x) (v b x)) μ := (hu i j).sub hleft
  have hd2 : Integrable (fun x => inner ℝ (u i x) (u j x) -
      (∑ b, A j b * inner ℝ (u i x) (v b x)) -
      ∑ a, A i a * inner ℝ (u j x) (v a x)) μ := hd1.sub hright
  have heq : (fun x => inner ℝ (r i x) (r j x)) = fun x =>
      inner ℝ (u i x) (u j x) - (∑ b, A j b * inner ℝ (u i x) (v b x)) -
        (∑ a, A i a * inner ℝ (u j x) (v a x)) +
          ∑ a, ∑ b, A i a * (A j b * inner ℝ (v a x) (v b x)) := by
    funext x
    simp only [r, inner_sub_left, inner_sub_right, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, sum_sub_distrib]
    simp_rw [real_inner_comm (u j x)]
    have hs : (∑ b, ∑ a, A j b * (A i a * inner ℝ (v a x) (v b x))) =
        ∑ a, ∑ b, A i a * (A j b * inner ℝ (v a x) (v b x)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      ring
    rw [hs]
    ring
  change Integrable (fun x => inner ℝ (r i x) (r j x)) μ ∧ _
  rw [heq]
  constructor
  · exact (((hu i j).sub hleft).sub hright).add hquad
  · rw [integral_add hd2 hquad,
      integral_sub hd1 hright, integral_sub (hu i j) hleft,
      integral_finsetSum _ (fun b _ => (huv i b).const_mul (A j b)),
      integral_finsetSum _ (fun a _ => (huv j a).const_mul (A i a)),
      integral_finsetSum _ (fun a _ => integrable_finsetSum _
        (fun b _ => ((hv a b).const_mul (A j b)).const_mul (A i a)))]
    simp_rw [integral_finsetSum _
      (fun b _ => ((hv _ b).const_mul (A j b)).const_mul (A i _)),
      integral_const_mul, hvorth]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    change (∫ x, inner ℝ (u i x) (u j x) ∂μ) - (∑ b, A j b * A i b) -
      (∑ a, A i a * A j a) + (∑ a, A i a * A j a) = _
    simp only [mul_comm (A j _) (A i _)]
    ring

/-- For two averaged orthonormal frames, the diagonal projection deficits
are nonnegative, and an upper bound for them controls every cross-Gram
row-pairing error with the same constant. -/
theorem cross_gram_error_le_of_projection_deficits {k l : ℕ}
    (u : Fin l → ∀ x, V x) (v : Fin k → ∀ x, V x)
    (hu : ∀ i j, Integrable (fun x => inner ℝ (u i x) (u j x)) μ)
    (hv : ∀ i j, Integrable (fun x => inner ℝ (v i x) (v j x)) μ)
    (huv : ∀ i j, Integrable (fun x => inner ℝ (u i x) (v j x)) μ)
    (huorth : ∀ i j, (∫ x, inner ℝ (u i x) (u j x) ∂μ) = if i = j then 1 else 0)
    (hvorth : ∀ i j, (∫ x, inner ℝ (v i x) (v j x) ∂μ) = if i = j then 1 else 0)
    {ε : ℝ} :
    let A : Matrix (Fin l) (Fin k) ℝ := fun i j => ∫ x, inner ℝ (u i x) (v j x) ∂μ
    (∀ i, 1 - ∑ j, (A i j) ^ 2 ≤ ε) →
      (∀ i, 0 ≤ 1 - ∑ j, (A i j) ^ 2) ∧
      ∀ i j, |(A * Aᵀ) i j - if i = j then 1 else 0| ≤ ε := by
  dsimp only
  intro hdef
  let A : Matrix (Fin l) (Fin k) ℝ := fun i j => ∫ x, inner ℝ (u i x) (v j x) ∂μ
  let r := fun i x => u i x - ∑ j, A i j • v j x
  have hr := integral_inner_projection_residual u v hu hv huv hvorth
  have heq (i j : Fin l) : (∫ x, inner ℝ (r i x) (r j x) ∂μ) =
      (if i = j then 1 else 0) - (A * Aᵀ) i j := by
    exact (hr i j).2.trans (by rw [huorth]; rfl)
  have hdiag (i : Fin l) : (∫ x, inner ℝ (r i x) (r i x) ∂μ) =
      1 - ∑ j, (A i j) ^ 2 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, ite_true, ← pow_two] using heq i i
  constructor
  · intro i
    rw [← hdiag]
    exact integral_nonneg (fun x => real_inner_self_nonneg)
  · intro i j
    have hpoint (x : X) : |inner ℝ (r i x) (r j x)| ≤
        (inner ℝ (r i x) (r i x) + inner ℝ (r j x) (r j x)) / 2 := by
      have hCS := abs_real_inner_le_norm (r i x) (r j x)
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg (‖r i x‖ - ‖r j x‖)]
    have hbound : |∫ x, inner ℝ (r i x) (r j x) ∂μ| ≤
        ((∫ x, inner ℝ (r i x) (r i x) ∂μ) +
          ∫ x, inner ℝ (r j x) (r j x) ∂μ) / 2 := by
      calc
        _ ≤ ∫ x, |inner ℝ (r i x) (r j x)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x, (inner ℝ (r i x) (r i x) + inner ℝ (r j x) (r j x)) / 2 ∂μ :=
          integral_mono (hr i j).1.norm (((hr i i).1.add (hr j j).1).div_const 2) hpoint
        _ = _ := by rw [integral_div, integral_add (hr i i).1 (hr j j).1]
    rw [heq, abs_sub_comm, hdiag, hdiag] at hbound
    exact hbound.trans (by linarith [hdef i, hdef j])
end InnerProductSpace

open Finset MeasureTheory
namespace InnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]

private theorem integrable_inner_residual {k : ℕ}
    (u : ∀ x, V x) (v : Fin k → ∀ x, V x) (c : Fin k → ℝ)
    (hu : Integrable (fun x => inner ℝ (u x) (u x)) μ)
    (hv : ∀ i j, Integrable (fun x => inner ℝ (v i x) (v j x)) μ)
    (huv : ∀ j, Integrable (fun x => inner ℝ (u x) (v j x)) μ) :
    Integrable (fun x => inner ℝ (u x - ∑ j, c j • v j x) (u x - ∑ j, c j • v j x)) μ := by
  have hcross := integrable_finsetSum univ (fun j _ => (huv j).const_mul (c j))
  have hquad := integrable_finsetSum univ (fun i _ => integrable_finsetSum univ
    (fun j _ => ((hv i j).const_mul (c j)).const_mul (c i)))
  have ht : Integrable (fun x => inner ℝ (u x) (u x) -
      2 * (∑ j, c j * inner ℝ (u x) (v j x)) +
        (∑ i, ∑ j, c i * (c j * inner ℝ (v i x) (v j x)))) μ :=
    (hu.sub (hcross.const_mul 2)).add hquad
  convert ht using 1
  funext x
  simp only [inner_sub_left, inner_sub_right, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, mul_sum]
  simp_rw [real_inner_comm (u x)]
  have hsym : (∑ i, ∑ j, c i * (c j * inner ℝ (v j x) (v i x))) =
      ∑ i, ∑ j, c i * (c j * inner ℝ (v i x) (v j x)) := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [real_inner_comm (v i x) (v j x)]
  simp only [sum_sub_distrib]
  rw [hsym]
  simp only [← mul_sum]
  ring

/-- Positive projection deficit yields a canonical extra averaged
orthonormal field: the normalized residual against the given frame.
All integrability is derived from the original Gram pairings. -/
theorem averaged_gram_fin_cons_normalized_residual {k : ℕ}
    (u : ∀ x, V x) (v : Fin k → ∀ x, V x)
    (hu : Integrable (fun x => inner ℝ (u x) (u x)) μ)
    (hv : ∀ i j, Integrable (fun x => inner ℝ (v i x) (v j x)) μ)
    (huv : ∀ j, Integrable (fun x => inner ℝ (u x) (v j x)) μ)
    (huunit : (∫ x, inner ℝ (u x) (u x) ∂μ) = 1)
    (hvorth : ∀ i j, (∫ x, inner ℝ (v i x) (v j x) ∂μ) = if i = j then 1 else 0) :
    let A := fun j => ∫ x, inner ℝ (u x) (v j x) ∂μ
    let d := 1 - ∑ j, (A j) ^ 2
    0 < d →
    let w : Fin (k + 1) → ∀ x, V x :=
      Fin.cons (fun x => (Real.sqrt d)⁻¹ • (u x - ∑ j, A j • v j x)) v
    (∀ i j, Integrable (fun x => inner ℝ (w i x) (w j x)) μ) ∧
      ∀ i j, (∫ x, inner ℝ (w i x) (w j x) ∂μ) = if i = j then 1 else 0 := by
  dsimp only
  intro hd
  let A := fun j => ∫ x, inner ℝ (u x) (v j x) ∂μ
  let d := 1 - ∑ j, (A j) ^ 2
  let r : ∀ x, V x := fun x => u x - ∑ j, A j • v j x
  have hri : Integrable (fun x => inner ℝ (r x) (r x)) μ :=
    integrable_inner_residual u v A hu hv huv
  have hrv (j : Fin k) : Integrable (fun x => inner ℝ (r x) (v j x)) μ := by
    have ht := (huv j).sub (integrable_finsetSum univ
      (fun i _ => (hv i j).const_mul (A i)))
    convert ht using 1
    funext x
    simp only [r, inner_sub_left, sum_inner, real_inner_smul_left, Pi.sub_apply]
  have hrzero (j : Fin k) : (∫ x, inner ℝ (r x) (v j x) ∂μ) = 0 := by
    simp only [r, inner_sub_left, sum_inner, real_inner_smul_left]
    rw [integral_sub (huv j) (integrable_finsetSum univ
      (fun i _ => (hv i j).const_mul (A i))),
      integral_finsetSum _ (fun i _ => (hv i j).const_mul (A i))]
    simp only [integral_const_mul, hvorth, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true, A, sub_self]
  have hrunit : (∫ x, inner ℝ (r x) (r x) ∂μ) = d := by
    have he := integral_norm_row_sub_sq_eq u v A hu hv huv huunit hvorth
    simp only [A, sub_self, zero_pow (by decide : 2 ≠ 0), sum_const_zero, zero_add] at he
    have hrnorm : (fun x => inner ℝ (r x) (r x)) =
        fun x => ‖(∑ j, A j • v j x) - u x‖ ^ 2 := by
      funext x
      rw [real_inner_self_eq_norm_sq]
      exact congrArg (fun t : ℝ => t ^ 2) (norm_sub_rev _ _)
    rw [hrnorm]
    exact he
  have hsqrt : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd.le
  have hsqrt0 : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  constructor
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simpa only [Fin.cons_zero, real_inner_smul_left, real_inner_smul_right] using
        (hri.const_mul (Real.sqrt d)⁻¹).const_mul (Real.sqrt d)⁻¹
    · simpa only [Fin.cons_zero, Fin.cons_succ, real_inner_smul_left] using
        (hrv b).const_mul (Real.sqrt d)⁻¹
    · simpa only [Fin.cons_zero, Fin.cons_succ, real_inner_smul_right,
        real_inner_comm (v a _)] using (hrv a).const_mul (Real.sqrt d)⁻¹
    · exact hv a b
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp only [Fin.cons_zero, real_inner_smul_left, real_inner_smul_right,
        integral_const_mul, ite_true]
      change (Real.sqrt d)⁻¹ * ((Real.sqrt d)⁻¹ * ∫ x, inner ℝ (r x) (r x) ∂μ) = 1
      rw [hrunit]
      field_simp
      nlinarith only [hsqrt]
    · simp only [Fin.cons_zero, Fin.cons_succ, real_inner_smul_left, integral_const_mul]
      change (Real.sqrt d)⁻¹ * ∫ x, inner ℝ (r x) (v b x) ∂μ = _
      rw [hrzero]
      simp only [mul_zero, (Fin.succ_ne_zero b).symm, ite_false]
    · simp only [Fin.cons_zero, Fin.cons_succ, real_inner_smul_right, integral_const_mul]
      change (Real.sqrt d)⁻¹ * ∫ x, inner ℝ (v a x) (r x) ∂μ = _
      have hswap : (fun x => inner ℝ (v a x) (r x)) = fun x => inner ℝ (r x) (v a x) := by
        funext x
        exact real_inner_comm _ _
      rw [hswap, hrzero]
      simp only [mul_zero, Fin.succ_ne_zero, ite_false]
    · simpa only [Fin.cons_succ, Fin.succ_inj] using hvorth a b
end InnerProductSpace
namespace InnerProductSpace
open Finset MeasureTheory Matrix
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]

/-- Either all actual cross-Gram row errors are small, or a canonical
normalized projection residual adds an averaged orthonormal direction.
This is an algebraic alternative, without a geometric symmetry assertion. -/
theorem cross_gram_close_or_extra_averaged_direction {k l : ℕ}
    (u : Fin l → ∀ x, V x) (v : Fin k → ∀ x, V x)
    (hu : ∀ i j, Integrable (fun x => inner ℝ (u i x) (u j x)) μ)
    (hv : ∀ i j, Integrable (fun x => inner ℝ (v i x) (v j x)) μ)
    (huv : ∀ i j, Integrable (fun x => inner ℝ (u i x) (v j x)) μ)
    (huorth : ∀ i j, (∫ x, inner ℝ (u i x) (u j x) ∂μ) = if i = j then 1 else 0)
    (hvorth : ∀ i j, (∫ x, inner ℝ (v i x) (v j x) ∂μ) = if i = j then 1 else 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let A : Matrix (Fin l) (Fin k) ℝ := fun i j => ∫ x, inner ℝ (u i x) (v j x) ∂μ
    (∀ i j, |(A * Aᵀ) i j - if i = j then 1 else 0| ≤ ε) ∨
      ∃ i, let d := 1 - ∑ j, (A i j) ^ 2
        ε < d ∧
        let w : Fin (k + 1) → ∀ x, V x :=
          Fin.cons (fun x => (Real.sqrt d)⁻¹ • (u i x - ∑ j, A i j • v j x)) v
        (∀ a b, Integrable (fun x => inner ℝ (w a x) (w b x)) μ) ∧
          ∀ a b, (∫ x, inner ℝ (w a x) (w b x) ∂μ) = if a = b then 1 else 0 := by
  classical
  dsimp only
  let A : Matrix (Fin l) (Fin k) ℝ := fun i j => ∫ x, inner ℝ (u i x) (v j x) ∂μ
  by_cases hclose : ∀ i j, |(A * Aᵀ) i j - if i = j then 1 else 0| ≤ ε
  · exact Or.inl hclose
  · right
    have hfail : ¬ ∀ i, 1 - ∑ j, (A i j) ^ 2 ≤ ε := fun h =>
      hclose (cross_gram_error_le_of_projection_deficits u v hu hv huv huorth hvorth h).2
    push Not at hfail
    obtain ⟨i, hi⟩ := hfail
    refine ⟨i, hi, ?_⟩
    exact averaged_gram_fin_cons_normalized_residual (u i) v (hu i i) hv (huv i)
      (by simpa using huorth i i) hvorth (hε.trans_lt hi)
end InnerProductSpace

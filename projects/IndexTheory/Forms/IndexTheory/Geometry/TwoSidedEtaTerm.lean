import IndexTheory.Geometry.SpaceFormEtaCotangent

/-!
# The eta term of a two-sided rotation of `S³`

For `x ↦ a x b̄` with `Re a = α`, `Re b = β`, the eigenvalue `m` of `B` on `S³` contributes
`U_m(α) U_{m-2}(β)` and the eigenvalue `-m` contributes `U_{m-2}(α) U_m(β)` to the equivariant
eta series, so its Dirichlet coefficient is `pairCoef α β m`. Writing `α = cos A`, `β = cos B`,
`pairCoef = (sin(A - B) sin(m(A + B)) - sin(A + B) sin(m(A - B))) / (sin A sin B)`
(`pairCoef_trig`), so the series continues to the entire function `etaPair α β` built from the
sine zeta function; for `α` or `β = ±1` it reduces to the one-sided term `etaOne` of the right
action. The value at `s = 0` is `(α + β)/(α - β)` (`etaPair_zero`, with `x / 0 = 0`).
-/

noncomputable section

open Set Filter
open scoped Real

namespace IndexTheory

namespace TwoSidedEta

open SpaceFormEta CotZeta HurwitzZeta

/-! ### The one-sided term -/

/-- The one-sided term: `etaTwist` at the half rotation angle, or `0` for `c = ±1`. -/
def etaOne (c : ℝ) (s : ℂ) : ℂ :=
  if c ∈ Ioo (-1 : ℝ) 1 then etaTwist (Real.arccos c / (2 * Real.pi)) s else 0

theorem differentiable_etaOne (c : ℝ) : Differentiable ℂ (etaOne c) := by
  unfold etaOne
  split_ifs with h
  · apply differentiable_etaTwist
    have h1 := Real.arccos_pos.mpr h.2
    have h2 := Real.arccos_lt_pi.mpr h.1
    constructor
    · positivity
    · rw [div_lt_one (by positivity)]
      linarith [Real.pi_pos]
  · exact differentiable_const 0

theorem hasSum_etaOne {c : ℝ} (hc : |c| ≤ 1) {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun m : ℕ => ((dCoef c m : ℝ) : ℂ) / (m : ℂ) ^ s) (etaOne c s) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  unfold etaOne
  split_ifs with hmem
  · set θ := Real.arccos c with hθ
    have hth1 : 0 < θ := Real.arccos_pos.mpr hmem.2
    have hth2 : θ < Real.pi := Real.arccos_lt_pi.mpr hmem.1
    have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hth1 hth2).ne'
    have hcos : Real.cos θ = c := Real.cos_arccos hmem.1.le hmem.2.le
    have hE := hasSum_etaTwist (θ / (2 * Real.pi)) (s := s) hs
    refine hE.congr_fun fun m => ?_
    have h2a : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
      field_simp
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Complex.zero_cpow hs0, dCoef]
    · rw [← hcos, dCoef_eq_trig hsin m hm, h2a]
      simp only [mul_comm θ (m : ℝ)]
      push_cast
      ring
  · have hcases : c = 1 ∨ c = -1 := by
      rcases abs_le.mp hc with ⟨h1, h2⟩
      by_contra hne
      push Not at hne
      exact hmem ⟨lt_of_le_of_ne h1 (Ne.symm hne.2), lt_of_le_of_ne h2 hne.1⟩
    have hz : ∀ m, dCoef c m = 0 := by
      rcases hcases with h | h
      · intro m
        rw [h]
        exact dCoef_one m
      · intro m
        rw [h]
        exact dCoef_neg_one m
    have e : (fun m : ℕ => ((dCoef c m : ℝ) : ℂ) / (m : ℂ) ^ s) = fun _ => 0 := by
      funext m
      rw [hz m]
      simp
    rw [e]
    exact hasSum_zero

theorem etaOne_zero (c : ℝ) :
    etaOne c 0 = ((if c ∈ Ioo (-1 : ℝ) 1 then (1 + c) / (1 - c) else 0 : ℝ) : ℂ) := by
  unfold etaOne
  split_ifs with hmem
  · set θ := Real.arccos c with hθ
    have hth1 : 0 < θ := Real.arccos_pos.mpr hmem.2
    have hth2 : θ < Real.pi := Real.arccos_lt_pi.mpr hmem.1
    have ha : θ / (2 * Real.pi) ∈ Ioo (0 : ℝ) (1 / 2) := by
      constructor
      · positivity
      · rw [div_lt_iff₀ (by positivity)]
        linarith
    rw [etaTwist_zero ha]
    have e : Real.pi * (θ / (2 * Real.pi)) = θ / 2 := by
      field_simp
    rw [e, cot_sq_half θ, Real.cos_arccos hmem.1.le hmem.2.le]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  · simp

/-! ### The two-sided Dirichlet coefficient -/

/-- `U_m(α) U_{m-2}(β) - U_{m-2}(α) U_m(β)` for `m ≥ 2`, and `0` for `m < 2`. -/
def pairCoef (α β : ℝ) (m : ℕ) : ℝ :=
  if 2 ≤ m then chU α m * chU β (m - 2) - chU α (m - 2) * chU β m else 0

theorem pairCoef_self (α : ℝ) (m : ℕ) : pairCoef α α m = 0 := by
  unfold pairCoef
  split_ifs
  · ring
  · rfl

theorem negOnePow_sub_two (m : ℕ) (h2 : 2 ≤ m) :
    (((m - 2 : ℕ) : ℤ).negOnePow : ℝ) = (((m : ℕ) : ℤ).negOnePow : ℝ) := by
  have e : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by
    rw [Nat.cast_sub h2]
    push_cast
    ring
  have h2' : (2 : ℤ).negOnePow = 1 := by simpa using Int.negOnePow_two_mul 1
  rw [e, Int.negOnePow_sub, h2', mul_one]

theorem pairCoef_one_left (β : ℝ) (m : ℕ) : pairCoef 1 β m = dCoef β m := by
  unfold pairCoef dCoef chU
  split_ifs with h2 h1 h1
  · rw [Polynomial.Chebyshev.U_eval_one, Polynomial.Chebyshev.U_eval_one]
    push_cast [Nat.cast_sub h2]
    ring
  · omega
  · have : m = 1 := by omega
    subst this
    push_cast
    ring
  · ring

theorem pairCoef_one_right (α : ℝ) (m : ℕ) : pairCoef α 1 m = -dCoef α m := by
  unfold pairCoef dCoef chU
  split_ifs with h2 h1 h1
  · rw [Polynomial.Chebyshev.U_eval_one, Polynomial.Chebyshev.U_eval_one]
    push_cast [Nat.cast_sub h2]
    ring
  · omega
  · have : m = 1 := by omega
    subst this
    push_cast
    ring
  · ring

theorem pairCoef_neg_one_left (β : ℝ) (m : ℕ) : pairCoef (-1) β m = dCoef (-β) m := by
  unfold pairCoef dCoef chU
  split_ifs with h2 h1 h1
  · rw [Polynomial.Chebyshev.U_eval_neg_one, Polynomial.Chebyshev.U_eval_neg_one,
      Polynomial.Chebyshev.U_eval_neg, Polynomial.Chebyshev.U_eval_neg]
    rw [negOnePow_sub_two m h2]
    push_cast [Nat.cast_sub h2]
    ring
  · omega
  · have : m = 1 := by omega
    subst this
    push_cast
    ring
  · ring

theorem pairCoef_neg_one_right (α : ℝ) (m : ℕ) : pairCoef α (-1) m = -dCoef (-α) m := by
  unfold pairCoef dCoef chU
  split_ifs with h2 h1 h1
  · rw [Polynomial.Chebyshev.U_eval_neg_one, Polynomial.Chebyshev.U_eval_neg_one,
      Polynomial.Chebyshev.U_eval_neg, Polynomial.Chebyshev.U_eval_neg]
    rw [negOnePow_sub_two m h2]
    push_cast [Nat.cast_sub h2]
    ring
  · omega
  · have : m = 1 := by omega
    subst this
    push_cast
    ring
  · ring

/-- **Trigonometric form of the coefficient.** -/
theorem pairCoef_trig {A B : ℝ} (hA : Real.sin A ≠ 0) (hB : Real.sin B ≠ 0) (m : ℕ) :
    pairCoef (Real.cos A) (Real.cos B) m =
      (Real.sin (A - B) * Real.sin (m * (A + B)) - Real.sin (A + B) * Real.sin (m * (A - B))) /
        (Real.sin A * Real.sin B) := by
  rw [eq_div_iff (mul_ne_zero hA hB)]
  have hU : ∀ (θ : ℝ) (k : ℕ), chU (Real.cos θ) k * Real.sin θ = Real.sin (((k : ℝ) + 1) * θ) := by
    intro θ k
    simp
  unfold pairCoef
  split_ifs with h2
  · have e : (chU (Real.cos A) m * chU (Real.cos B) (m - 2) -
        chU (Real.cos A) (m - 2) * chU (Real.cos B) m) * (Real.sin A * Real.sin B) =
        (chU (Real.cos A) m * Real.sin A) * (chU (Real.cos B) (m - 2) * Real.sin B) -
          (chU (Real.cos A) (m - 2) * Real.sin A) * (chU (Real.cos B) m * Real.sin B) := by ring
    rw [e, hU, hU, hU, hU]
    have e2 : ((m - 2 : ℕ) : ℝ) + 1 = (m : ℝ) - 1 := by
      rw [Nat.cast_sub h2]
      push_cast
      ring
    rw [e2, show ((m : ℝ) + 1) * A = m * A + A by ring, show ((m : ℝ) - 1) * B = m * B - B by ring,
      show ((m : ℝ) - 1) * A = m * A - A by ring, show ((m : ℝ) + 1) * B = m * B + B by ring,
      show (m : ℝ) * (A + B) = m * A + m * B by ring, show (m : ℝ) * (A - B) = m * A - m * B by ring]
    simp only [Real.sin_add, Real.sin_sub]
    ring
  · have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · simp only [Nat.cast_one, one_mul, zero_mul]
      ring

/-! ### The two-sided term -/

/-- The `γ`-term of the eta function of a two-sided rotation with `Re a = α`, `Re b = β`. -/
def etaPair (α β : ℝ) (s : ℂ) : ℂ :=
  if α = β then 0
  else if α = 1 then etaOne β s
  else if α = -1 then etaOne (-β) s
  else if β = 1 then -etaOne α s
  else if β = -1 then -etaOne (-α) s
  else ((Real.sin (Real.arccos α - Real.arccos β) : ℂ) *
      sinZeta (((Real.arccos α + Real.arccos β) / (2 * π) : ℝ) : UnitAddCircle) s -
    (Real.sin (Real.arccos α + Real.arccos β) : ℂ) *
      sinZeta (((Real.arccos α - Real.arccos β) / (2 * π) : ℝ) : UnitAddCircle) s) /
    ((Real.sin (Real.arccos α) * Real.sin (Real.arccos β) : ℝ) : ℂ)

theorem differentiable_etaPair (α β : ℝ) : Differentiable ℂ (etaPair α β) := by
  unfold etaPair
  split_ifs
  · exact differentiable_const 0
  · exact differentiable_etaOne β
  · exact differentiable_etaOne (-β)
  · exact (differentiable_etaOne α).neg
  · exact (differentiable_etaOne (-α)).neg
  · exact (((differentiable_const _).mul (differentiableAt_sinZeta _)).sub
      ((differentiable_const _).mul (differentiableAt_sinZeta _))).div_const _

theorem mem_Ioo_of_ne {c : ℝ} (hc : |c| ≤ 1) (h1 : c ≠ 1) (h2 : c ≠ -1) :
    c ∈ Ioo (-1 : ℝ) 1 := by
  rcases abs_le.mp hc with ⟨ha, hb⟩
  exact ⟨lt_of_le_of_ne ha (Ne.symm h2), lt_of_le_of_ne hb h1⟩

/-- **Dirichlet series of the two-sided term** for `Re s > 2`. -/
theorem hasSum_etaPair {α β : ℝ} (hα : |α| ≤ 1) (hβ : |β| ≤ 1) {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun m : ℕ => ((pairCoef α β m : ℝ) : ℂ) / (m : ℂ) ^ s) (etaPair α β s) := by
  unfold etaPair
  split_ifs with h1 h2 h3 h4 h5
  · subst h1
    have e : (fun m : ℕ => ((pairCoef α α m : ℝ) : ℂ) / (m : ℂ) ^ s) = fun _ => 0 := by
      funext m
      rw [pairCoef_self]
      simp
    rw [e]
    exact hasSum_zero
  · subst h2
    simp only [pairCoef_one_left]
    exact hasSum_etaOne hβ hs
  · subst h3
    simp only [pairCoef_neg_one_left]
    exact hasSum_etaOne (by rwa [abs_neg]) hs
  · subst h4
    have h := (hasSum_etaOne hα hs).neg
    refine h.congr_fun fun m => ?_
    rw [pairCoef_one_right]
    push_cast
    ring
  · subst h5
    have h := (hasSum_etaOne (c := -α) (by rwa [abs_neg]) hs).neg
    refine h.congr_fun fun m => ?_
    rw [pairCoef_neg_one_right]
    push_cast
    ring
  · have hαI := mem_Ioo_of_ne hα h2 h3
    have hβI := mem_Ioo_of_ne hβ h4 h5
    set A := Real.arccos α with hAdef
    set B := Real.arccos β with hBdef
    have hA : Real.sin A ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hαI.2)
      (Real.arccos_lt_pi.mpr hαI.1)).ne'
    have hB : Real.sin B ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hβI.2)
      (Real.arccos_lt_pi.mpr hβI.1)).ne'
    have hcA : Real.cos A = α := Real.cos_arccos hαI.1.le hαI.2.le
    have hcB : Real.cos B = β := Real.cos_arccos hβI.1.le hβI.2.le
    have hP := hasSum_nat_sinZeta ((A + B) / (2 * π)) (s := s) (by linarith)
    have hQ := hasSum_nat_sinZeta ((A - B) / (2 * π)) (s := s) (by linarith)
    have h := ((hP.mul_left (Real.sin (A - B) : ℂ)).sub (hQ.mul_left (Real.sin (A + B) : ℂ))).div_const
      ((Real.sin A * Real.sin B : ℝ) : ℂ)
    refine h.congr_fun fun m => ?_
    have eP : 2 * π * ((A + B) / (2 * π)) * m = m * (A + B) := by
      field_simp
    have eQ : 2 * π * ((A - B) / (2 * π)) * m = m * (A - B) := by
      field_simp
    rw [eP, eQ]
    conv_lhs => rw [← hcA, ← hcB, pairCoef_trig hA hB m]
    push_cast
    ring

/-! ### The value at `s = 0` -/

theorem cot_neg' (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

/-- `sinZeta (θ/2π) 0 = cot(θ/2)/2` for `0 < |θ| < 2π`. -/
theorem sinZeta_zero_of_ne {θ : ℝ} (h0 : θ ≠ 0) (h1 : -(2 * π) < θ) (h2 : θ < 2 * π) :
    sinZeta (((θ / (2 * π) : ℝ)) : UnitAddCircle) 0 = ((Real.cot (θ / 2) / 2 : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  rcases lt_or_gt_of_ne h0 with hn | hp
  · have hmem : -θ / (2 * π) ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · apply div_pos <;> linarith
      · rw [div_lt_one (by positivity)]
        linarith
    have e : ((θ / (2 * π) : ℝ) : UnitAddCircle) = -((-θ / (2 * π) : ℝ) : UnitAddCircle) := by
      rw [← AddCircle.coe_neg, neg_div, neg_neg]
    rw [e, sinZeta_neg, sinZeta_zero hmem]
    have e2 : π * (-θ / (2 * π)) = -(θ / 2) := by
      field_simp
    rw [e2, cot_neg']
    push_cast
    ring
  · have hmem : θ / (2 * π) ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_lt_one (by positivity)]
        exact h2
    rw [sinZeta_zero hmem]
    have e2 : π * (θ / (2 * π)) = θ / 2 := by
      field_simp
    rw [e2]

/-- The algebraic identity behind the value at `0`, in half-angle variables. -/
theorem eta_value_alg (sa ca sb cb : ℝ) (h1 : sa ^ 2 + ca ^ 2 = 1) (h2 : sb ^ 2 + cb ^ 2 = 1) :
    ((2 * (sa * cb - ca * sb) * (ca * cb + sa * sb)) * (ca * cb - sa * sb) * (sa * cb - ca * sb) -
      (2 * (sa * cb + ca * sb) * (ca * cb - sa * sb)) * (ca * cb + sa * sb) * (sa * cb + ca * sb)) *
        ((ca ^ 2 - sa ^ 2) - (cb ^ 2 - sb ^ 2)) =
      ((ca ^ 2 - sa ^ 2) + (cb ^ 2 - sb ^ 2)) *
        (2 * (2 * sa * ca) * (2 * sb * cb) * (sa * cb + ca * sb) * (sa * cb - ca * sb)) := by
  linear_combination
    (-8 * ca * cb * sa * sb * (cb - sb) * (cb + sb) * (ca ^ 2 + cb ^ 2 - sa ^ 2 + sb ^ 2 - 1)) * h1 +
    (8 * ca * cb * sa * sb * (2 * ca ^ 2 - 1) * (cb - sb) * (cb + sb)) * h2

/-- The value identity in half-angle variables, with the divisions. -/
theorem eta_value_ring (sa ca sb cb : ℝ) (h1 : sa ^ 2 + ca ^ 2 = 1) (h2 : sb ^ 2 + cb ^ 2 = 1)
    (hA : 2 * sa * ca ≠ 0) (hB : 2 * sb * cb ≠ 0) (hP : sa * cb + ca * sb ≠ 0)
    (hQ : sa * cb - ca * sb ≠ 0) (hAB : (ca ^ 2 - sa ^ 2) - (cb ^ 2 - sb ^ 2) ≠ 0) :
    ((2 * (sa * cb - ca * sb) * (ca * cb + sa * sb)) *
          ((ca * cb - sa * sb) / (sa * cb + ca * sb) / 2) -
        (2 * (sa * cb + ca * sb) * (ca * cb - sa * sb)) *
          ((ca * cb + sa * sb) / (sa * cb - ca * sb) / 2)) / ((2 * sa * ca) * (2 * sb * cb)) =
      ((ca ^ 2 - sa ^ 2) + (cb ^ 2 - sb ^ 2)) / ((ca ^ 2 - sa ^ 2) - (cb ^ 2 - sb ^ 2)) := by
  have hX : (2 * (sa * cb - ca * sb) * (ca * cb + sa * sb)) *
        ((ca * cb - sa * sb) / (sa * cb + ca * sb) / 2) -
      (2 * (sa * cb + ca * sb) * (ca * cb - sa * sb)) *
        ((ca * cb + sa * sb) / (sa * cb - ca * sb) / 2) =
      ((2 * (sa * cb - ca * sb) * (ca * cb + sa * sb)) * (ca * cb - sa * sb) * (sa * cb - ca * sb) -
        (2 * (sa * cb + ca * sb) * (ca * cb - sa * sb)) * (ca * cb + sa * sb) *
          (sa * cb + ca * sb)) / (2 * (sa * cb + ca * sb) * (sa * cb - ca * sb)) := by
    field_simp
  rw [hX, div_div, div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hP) hQ)
    (mul_ne_zero hA hB)) hAB]
  linear_combination eta_value_alg sa ca sb cb h1 h2

/-- **The value of the two-sided term at `0`** in terms of the angles `A, B`. -/
theorem trig_eta_value {A B : ℝ} (hA : Real.sin A ≠ 0) (hB : Real.sin B ≠ 0)
    (hP : Real.sin ((A + B) / 2) ≠ 0) (hQ : Real.sin ((A - B) / 2) ≠ 0)
    (hAB : Real.cos A - Real.cos B ≠ 0) :
    (Real.sin (A - B) * (Real.cot ((A + B) / 2) / 2) -
        Real.sin (A + B) * (Real.cot ((A - B) / 2) / 2)) / (Real.sin A * Real.sin B) =
      (Real.cos A + Real.cos B) / (Real.cos A - Real.cos B) := by
  have two : ∀ x : ℝ, x = 2 * (x / 2) := fun x => by ring
  have hs2 : ∀ x : ℝ, Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := fun x => by
    conv_lhs => rw [two x]
    rw [Real.sin_two_mul]
  have hc2 : ∀ x : ℝ, Real.cos x = Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 := fun x => by
    conv_lhs => rw [two x]
    rw [Real.cos_two_mul]
    linear_combination Real.sin_sq_add_cos_sq (x / 2)
  have eP : (A + B) / 2 = A / 2 + B / 2 := by ring
  have eQ : (A - B) / 2 = A / 2 - B / 2 := by ring
  have hsP : Real.sin (A + B) = 2 * (Real.sin (A / 2) * Real.cos (B / 2) +
      Real.cos (A / 2) * Real.sin (B / 2)) * (Real.cos (A / 2) * Real.cos (B / 2) -
        Real.sin (A / 2) * Real.sin (B / 2)) := by
    rw [hs2 (A + B), eP, Real.sin_add, Real.cos_add]
  have hsQ : Real.sin (A - B) = 2 * (Real.sin (A / 2) * Real.cos (B / 2) -
      Real.cos (A / 2) * Real.sin (B / 2)) * (Real.cos (A / 2) * Real.cos (B / 2) +
        Real.sin (A / 2) * Real.sin (B / 2)) := by
    rw [hs2 (A - B), eQ, Real.sin_sub, Real.cos_sub]
  have hcotP : Real.cot ((A + B) / 2) = (Real.cos (A / 2) * Real.cos (B / 2) -
      Real.sin (A / 2) * Real.sin (B / 2)) / (Real.sin (A / 2) * Real.cos (B / 2) +
        Real.cos (A / 2) * Real.sin (B / 2)) := by
    rw [Real.cot_eq_cos_div_sin, eP, Real.sin_add, Real.cos_add]
  have hcotQ : Real.cot ((A - B) / 2) = (Real.cos (A / 2) * Real.cos (B / 2) +
      Real.sin (A / 2) * Real.sin (B / 2)) / (Real.sin (A / 2) * Real.cos (B / 2) -
        Real.cos (A / 2) * Real.sin (B / 2)) := by
    rw [Real.cot_eq_cos_div_sin, eQ, Real.sin_sub, Real.cos_sub]
  rw [eP, Real.sin_add] at hP
  rw [eQ, Real.sin_sub] at hQ
  rw [hs2 A] at hA
  rw [hs2 B] at hB
  rw [hc2 A, hc2 B] at hAB
  rw [hsP, hsQ, hcotP, hcotQ, hs2 A, hs2 B, hc2 A, hc2 B]
  exact eta_value_ring _ _ _ _ (Real.sin_sq_add_cos_sq _) (Real.sin_sq_add_cos_sq _) hA hB hP hQ hAB

/-- **The value at `s = 0`:** `etaPair α β 0 = (α + β)/(α - β)` for `|α|, |β| ≤ 1`. -/
theorem etaPair_zero {α β : ℝ} (hα : |α| ≤ 1) (hβ : |β| ≤ 1) :
    etaPair α β 0 = (((α + β) / (α - β) : ℝ) : ℂ) := by
  unfold etaPair
  split_ifs with h1 h2 h3 h4 h5
  · rw [h1, sub_self, div_zero]
    simp
  · subst h2
    rw [etaOne_zero]
    split_ifs with hb
    · rfl
    · have : β = -1 := by
        rcases abs_le.mp hβ with ⟨hb1, hb2⟩
        by_contra hne
        exact hb ⟨lt_of_le_of_ne hb1 (Ne.symm hne), lt_of_le_of_ne hb2 (Ne.symm h1)⟩
      subst this
      norm_num
  · subst h3
    rw [etaOne_zero]
    split_ifs with hb
    · congr 1
      have hb' : (1 : ℝ) - -β ≠ 0 := by linarith [hb.1, hb.2]
      have hb'' : (-1 : ℝ) - β ≠ 0 := by linarith [hb.1, hb.2]
      rw [div_eq_div_iff hb' hb'']
      ring
    · have : β = 1 := by
        rcases abs_le.mp hβ with ⟨hb1, hb2⟩
        by_contra hne
        exact hb ⟨by linarith [lt_of_le_of_ne hb2 hne], by
          linarith [lt_of_le_of_ne hb1 (Ne.symm (fun h => h1 h.symm))]⟩
      subst this
      norm_num
  · subst h4
    have hαI := mem_Ioo_of_ne hα h2 h3
    rw [etaOne_zero, ite_eq_left hαI]
    have hd : (1 : ℝ) - α ≠ 0 := by linarith [hαI.2]
    have hd' : α - 1 ≠ 0 := by linarith [hαI.2]
    have e : -((1 + α) / (1 - α)) = (α + 1) / (α - 1) := by
      rw [neg_div', div_eq_div_iff hd hd']
      ring
    rw [← e, Complex.ofReal_neg]
  · subst h5
    have hαI := mem_Ioo_of_ne hα h2 h3
    have hαI' : -α ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hαI.2], by linarith [hαI.1]⟩
    rw [etaOne_zero, ite_eq_left hαI']
    have hd : (1 : ℝ) - -α ≠ 0 := by linarith [hαI.1]
    have hd' : α - -1 ≠ 0 := by linarith [hαI.1]
    have e : -((1 + -α) / (1 - -α)) = (α + -1) / (α - -1) := by
      rw [neg_div', div_eq_div_iff hd hd']
      ring
    rw [← e, Complex.ofReal_neg]
  · have hαI := mem_Ioo_of_ne hα h2 h3
    have hβI := mem_Ioo_of_ne hβ h4 h5
    set A := Real.arccos α with hAdef
    set B := Real.arccos β with hBdef
    have hA0 : 0 < A := Real.arccos_pos.mpr hαI.2
    have hAπ : A < π := Real.arccos_lt_pi.mpr hαI.1
    have hB0 : 0 < B := Real.arccos_pos.mpr hβI.2
    have hBπ : B < π := Real.arccos_lt_pi.mpr hβI.1
    have hcA : Real.cos A = α := Real.cos_arccos hαI.1.le hαI.2.le
    have hcB : Real.cos B = β := Real.cos_arccos hβI.1.le hβI.2.le
    have hAB : A ≠ B := fun h => h1 (by rw [← hcA, ← hcB, h])
    have hA : Real.sin A ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hA0 hAπ).ne'
    have hB : Real.sin B ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hB0 hBπ).ne'
    have hP : Real.sin ((A + B) / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    have hQ : Real.sin ((A - B) / 2) ≠ 0 := by
      intro h
      rcases lt_or_gt_of_ne hAB with hlt | hgt
      · have := Real.sin_neg_of_neg_of_neg_pi_lt (show (A - B) / 2 < 0 by linarith)
          (by linarith)
        linarith
      · have := Real.sin_pos_of_pos_of_lt_pi (show 0 < (A - B) / 2 by linarith) (by linarith)
        linarith
    have hcos : Real.cos A - Real.cos B ≠ 0 := by
      rw [hcA, hcB]
      exact sub_ne_zero.mpr h1
    rw [sinZeta_zero_of_ne (θ := A + B) (by linarith) (by linarith) (by linarith),
      sinZeta_zero_of_ne (θ := A - B) (sub_ne_zero.mpr hAB) (by linarith) (by linarith),
      ← hcA, ← hcB, ← trig_eta_value hA hB hP hQ hcos]
    push_cast
    ring

end TwoSidedEta

end IndexTheory

end

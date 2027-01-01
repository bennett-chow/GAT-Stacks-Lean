import IndexTheory.Analysis.APSHalfLineSmooth

/-!
# Derivative bounds for the half-line APS heat kernels

Every `u`-derivative of the half-line APS heat kernel is bounded by a polynomial in the
eigenvalue times `e^{-λ²t}` on compact sets, and similarly for the cut-off kernels.
-/
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology

namespace IndexTheory

namespace SpectralEta

/-- `erfc ≤ 2` everywhere. -/
theorem erfc_le_two (x : ℝ) : erfc x ≤ 2 := by
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hint : Integrable fun s : ℝ => Real.exp (-s ^ 2) := by
    have := integrable_exp_neg_mul_sq (b := 1) one_pos
    simpa using this
  have h1 : ∫ s in Ioi x, Real.exp (-s ^ 2) ≤ ∫ s, Real.exp (-s ^ 2) :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun s => (Real.exp_pos _).le)
  have h2 : ∫ s, Real.exp (-s ^ 2) = Real.sqrt Real.pi := by
    have := integral_gaussian 1
    simpa using this
  unfold erfc
  rw [h2] at h1
  calc 2 / Real.sqrt Real.pi * ∫ s in Ioi x, Real.exp (-s ^ 2)
      ≤ 2 / Real.sqrt Real.pi * Real.sqrt Real.pi :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 := by field_simp

/-- The Robin tail profile `H_a(w) = e^{a w} erfc(w/(2√t) + a√t)`. -/
def robinTail (t a w : ℝ) : ℝ := Real.exp (a * w) * erfc (w / (2 * Real.sqrt t) + a * Real.sqrt t)

theorem contDiff_robinTail (t a : ℝ) : ContDiff ℝ ∞ (robinTail t a) := by
  unfold robinTail
  exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_erfc.comp ((contDiff_id.div_const _).add contDiff_const))

/-- **The Robin tail solves `H′ = a H − 2 e^{-a²t} G_t`** (`G_t` the free heat kernel). -/
theorem hasDerivAt_robinTail {t : ℝ} (ht : 0 < t) (a w : ℝ) :
    HasDerivAt (robinTail t a)
      (a * robinTail t a w - 2 * Real.exp (-a ^ 2 * t) * freeHeatKernel t w) w := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 : HasDerivAt (fun w => Real.exp (a * w)) (Real.exp (a * w) * a) w :=
    ((hasDerivAt_id w).const_mul a).exp.congr_deriv (by simp)
  have h2 : HasDerivAt (fun w => w / (2 * Real.sqrt t) + a * Real.sqrt t) (1 / (2 * Real.sqrt t)) w :=
    ((hasDerivAt_id w).div_const _).add_const _
  have h3 := (hasDerivAt_erfc (w / (2 * Real.sqrt t) + a * Real.sqrt t)).comp w h2
  have h := h1.mul h3
  convert h using 1
  · funext x
    rfl
  set r := Real.sqrt t with hr
  have htr : t = r ^ 2 := (Real.sq_sqrt ht.le).symm
  have hsq : Real.sqrt (4 * Real.pi * t) = 2 * (Real.sqrt Real.pi * r) := by
    rw [htr, show 4 * Real.pi * r ^ 2 = (2 * r) ^ 2 * Real.pi by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    ring
  have hz : Real.exp (-(w / (2 * r) + a * r) ^ 2) =
      Real.exp (-a ^ 2 * t) * Real.exp (-w ^ 2 / (4 * t)) * Real.exp (-(a * w)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [htr]
    field_simp
    ring
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  unfold robinTail freeHeatKernel
  simp only [Function.comp_apply]
  rw [hz, hsq, Real.exp_neg (a * w)]
  have he := Real.exp_pos (a * w)
  field_simp
  ring


theorem exists_abs_robinTail_le {t : ℝ} (ht : 0 < t) {L : Set ℝ} (hL : IsCompact L) :
    ∃ C, 0 ≤ C ∧ ∀ a, 0 ≤ a → ∀ w ∈ L, |robinTail t a w| ≤ C * Real.exp (-a ^ 2 * t) := by
  obtain ⟨W, hW⟩ := hL.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  set W' := max W 0
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  set A0 := W' / (2 * t)
  refine ⟨2 * Real.exp (A0 * W') * Real.exp (A0 ^ 2 * t) + 2, by positivity, fun a ha w hw => ?_⟩
  have hwW : |w| ≤ W' := (Real.norm_eq_abs w ▸ hW w hw).trans (le_max_left _ _)
  have hE := erfc_nonneg (w / (2 * Real.sqrt t) + a * Real.sqrt t)
  rw [robinTail, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hE)]
  rcases le_or_gt A0 a with hA | hA
  · -- the erfc argument is nonnegative
    have hz : 0 ≤ w / (2 * Real.sqrt t) + a * Real.sqrt t := by
      have h1 : -W' / (2 * Real.sqrt t) ≤ w / (2 * Real.sqrt t) :=
        div_le_div_of_nonneg_right (by linarith [neg_abs_le w]) (by positivity)
      have h2 : W' / (2 * Real.sqrt t) ≤ a * Real.sqrt t := by
        rw [div_le_iff₀ (by positivity)]
        have : W' = A0 * (2 * t) := by
          simp only [A0]; field_simp
        have hst : Real.sqrt t * (2 * Real.sqrt t) = 2 * t := by
          rw [show Real.sqrt t * (2 * Real.sqrt t) = 2 * (Real.sqrt t * Real.sqrt t) by ring,
            Real.mul_self_sqrt ht.le]
        rw [this, mul_assoc, hst]
        exact mul_le_mul_of_nonneg_right hA (by positivity)
      have : -W' / (2 * Real.sqrt t) = -(W' / (2 * Real.sqrt t)) := neg_div _ _
      linarith
    have hb := erfc_le _ hz
    have hid : Real.exp (a * w) * Real.exp (-(w / (2 * Real.sqrt t) + a * Real.sqrt t) ^ 2) =
        Real.exp (-a ^ 2 * t) * Real.exp (-w ^ 2 / (4 * t)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      set r := Real.sqrt t with hr
      have htr : t = r ^ 2 := (Real.sq_sqrt ht.le).symm
      rw [htr]
      field_simp
      ring
    have hg : Real.exp (-w ^ 2 / (4 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    calc Real.exp (a * w) * erfc (w / (2 * Real.sqrt t) + a * Real.sqrt t)
        ≤ Real.exp (a * w) * (2 * Real.exp (-(w / (2 * Real.sqrt t) + a * Real.sqrt t) ^ 2)) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = 2 * (Real.exp (-a ^ 2 * t) * Real.exp (-w ^ 2 / (4 * t))) := by rw [← hid]; ring
      _ ≤ 2 * (Real.exp (-a ^ 2 * t) * 1) := by gcongr
      _ ≤ (2 * Real.exp (A0 * W') * Real.exp (A0 ^ 2 * t) + 2) * Real.exp (-a ^ 2 * t) := by
          nlinarith [Real.exp_pos (-a ^ 2 * t), Real.exp_pos (A0 * W'), Real.exp_pos (A0 ^ 2 * t),
            mul_pos (mul_pos (Real.exp_pos (A0 * W')) (Real.exp_pos (A0 ^ 2 * t)))
              (Real.exp_pos (-a ^ 2 * t))]
  · -- small `a`
    have h1 : Real.exp (a * w) ≤ Real.exp (A0 * W') := by
      apply Real.exp_le_exp.mpr
      have : a * w ≤ a * W' := mul_le_mul_of_nonneg_left ((le_abs_self w).trans hwW) ha
      have : a * W' ≤ A0 * W' := mul_le_mul_of_nonneg_right hA.le (le_max_right _ _)
      linarith
    have h2 : 1 ≤ Real.exp (A0 ^ 2 * t) * Real.exp (-a ^ 2 * t) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have : a ^ 2 ≤ A0 ^ 2 := pow_le_pow_left₀ ha hA.le 2
      nlinarith
    have he2 := erfc_le_two (w / (2 * Real.sqrt t) + a * Real.sqrt t)
    calc Real.exp (a * w) * erfc (w / (2 * Real.sqrt t) + a * Real.sqrt t)
        ≤ Real.exp (A0 * W') * 2 := mul_le_mul h1 he2 hE (Real.exp_pos _).le
      _ ≤ Real.exp (A0 * W') * 2 * (Real.exp (A0 ^ 2 * t) * Real.exp (-a ^ 2 * t)) :=
          le_mul_of_one_le_right (by positivity) h2
      _ ≤ (2 * Real.exp (A0 * W') * Real.exp (A0 ^ 2 * t) + 2) * Real.exp (-a ^ 2 * t) := by
          nlinarith [Real.exp_pos (-a ^ 2 * t)]

end SpectralEta

namespace SpectralEta

theorem deriv_robinTail {t : ℝ} (ht : 0 < t) (a : ℝ) :
    deriv (robinTail t a) =
      fun w => a * robinTail t a w - 2 * Real.exp (-a ^ 2 * t) * freeHeatKernel t w :=
  funext fun w => (hasDerivAt_robinTail ht a w).deriv

/-- Sup bounds of the derivatives of the free heat kernel on a compact set. -/
theorem exists_abs_iteratedDeriv_freeHeatKernel_le (t : ℝ) (m : ℕ) {L : Set ℝ}
    (hL : IsCompact L) : ∃ S, 0 ≤ S ∧ ∀ w ∈ L, |iteratedDeriv m (freeHeatKernel t) w| ≤ S := by
  obtain ⟨S, hS⟩ := hL.exists_bound_of_continuousOn
    ((contDiff_freeHeatKernel t).continuous_iteratedDeriv m (by simp)).continuousOn
  exact ⟨max S 0, le_max_right _ _, fun w hw =>
    (Real.norm_eq_abs _ ▸ hS w hw).trans (le_max_left _ _)⟩

/-- **Derivative bounds for the Robin tail**: `|∂^m H_a(w)| ≤ C (1 + a)^m e^{-a² t}` on a
compact set, uniformly in `a ≥ 0`. -/
theorem exists_abs_iteratedDeriv_robinTail_le {t : ℝ} (ht : 0 < t) {L : Set ℝ}
    (hL : IsCompact L) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ a, 0 ≤ a → ∀ w ∈ L,
      |iteratedDeriv m (robinTail t a) w| ≤ C * (1 + a) ^ m * Real.exp (-a ^ 2 * t) := by
  induction m with
  | zero =>
    obtain ⟨C, hC0, hC⟩ := exists_abs_robinTail_le ht hL
    exact ⟨C, hC0, fun a ha w hw => by simpa using hC a ha w hw⟩
  | succ m ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨S, hS0, hS⟩ := exists_abs_iteratedDeriv_freeHeatKernel_le t m hL
    refine ⟨C + 2 * S, by positivity, fun a ha w hw => ?_⟩
    rw [iteratedDeriv_succ', deriv_robinTail ht a]
    have hH : ContDiffAt ℝ m (fun w => a * robinTail t a w) w :=
      (contDiff_const.mul ((contDiff_robinTail t a).of_le (by simp))).contDiffAt
    have hG : ContDiffAt ℝ m (fun w => 2 * Real.exp (-a ^ 2 * t) * freeHeatKernel t w) w :=
      (contDiff_const.mul ((contDiff_freeHeatKernel t).of_le (by simp))).contDiffAt
    rw [iteratedDeriv_fun_sub hH hG, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    have e := Real.exp_pos (-a ^ 2 * t)
    have hp : 1 ≤ (1 + a) ^ m := one_le_pow₀ (by linarith)
    have hX := hC a ha w hw
    have hY := hS w hw
    calc |a * iteratedDeriv m (robinTail t a) w -
          2 * Real.exp (-a ^ 2 * t) * iteratedDeriv m (freeHeatKernel t) w|
        ≤ a * |iteratedDeriv m (robinTail t a) w| +
            2 * Real.exp (-a ^ 2 * t) * |iteratedDeriv m (freeHeatKernel t) w| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_two, abs_of_pos e]
      _ ≤ a * (C * (1 + a) ^ m * Real.exp (-a ^ 2 * t)) + 2 * Real.exp (-a ^ 2 * t) * S := by
          gcongr
      _ ≤ (C + 2 * S) * (1 + a) ^ (m + 1) * Real.exp (-a ^ 2 * t) := by
          rw [pow_succ (1 + a) m]
          have h1 : a * (C * (1 + a) ^ m * Real.exp (-a ^ 2 * t)) ≤
              C * ((1 + a) ^ m * (1 + a)) * Real.exp (-a ^ 2 * t) := by
            have : a ≤ 1 + a := by linarith
            have := mul_le_mul_of_nonneg_left this
              (mul_nonneg (mul_nonneg hC0 (by positivity : (0:ℝ) ≤ (1 + a) ^ m)) e.le)
            nlinarith
          have h2 : 2 * Real.exp (-a ^ 2 * t) * S ≤
              2 * S * ((1 + a) ^ m * (1 + a)) * Real.exp (-a ^ 2 * t) := by
            have : 1 ≤ (1 + a) ^ m * (1 + a) := by nlinarith
            nlinarith [mul_nonneg hS0 e.le]
          have hr : (C + 2 * S) * ((1 + a) ^ m * (1 + a)) * Real.exp (-a ^ 2 * t) =
              C * ((1 + a) ^ m * (1 + a)) * Real.exp (-a ^ 2 * t) +
                2 * S * ((1 + a) ^ m * (1 + a)) * Real.exp (-a ^ 2 * t) := by ring
          rw [hr]
          linarith [h1, h2]

/-- **Derivative bounds for the APS mode kernels in the space variable**: on a compact set of
`u`, `|∂_u^m k_λ(t, u, v)| ≤ C (1 + |λ|)^{m+1} e^{-λ² t}`, uniformly in `λ`. -/
theorem exists_abs_iteratedDeriv_apsHeatKernel_le {t : ℝ} (ht : 0 < t) (v : ℝ) (m : ℕ)
    {L : Set ℝ} (hL : IsCompact L) :
    ∃ C, 0 ≤ C ∧ ∀ lam, ∀ u ∈ L, |iteratedDeriv m (fun u => apsHeatKernel lam t u v) u| ≤
      C * (1 + |lam|) ^ (m + 1) * Real.exp (-lam ^ 2 * t) := by
  have hL1 : IsCompact ((fun u => u - v) '' L) := hL.image (continuous_id.sub continuous_const)
  have hL2 : IsCompact ((fun u => u + v) '' L) := hL.image (continuous_id.add continuous_const)
  obtain ⟨S1, hS10, hS1⟩ := exists_abs_iteratedDeriv_freeHeatKernel_le t m hL1
  obtain ⟨S2, hS20, hS2⟩ := exists_abs_iteratedDeriv_freeHeatKernel_le t m hL2
  obtain ⟨CH, hCH0, hCH⟩ := exists_abs_iteratedDeriv_robinTail_le ht hL2 m
  refine ⟨S1 + S2 + CH, by positivity, fun lam u hu => ?_⟩
  have hG := contDiff_freeHeatKernel t
  have g1 : |iteratedDeriv m (freeHeatKernel t) (u - v)| ≤ S1 := hS1 _ ⟨u, hu, rfl⟩
  have g2 : |iteratedDeriv m (freeHeatKernel t) (u + v)| ≤ S2 := hS2 _ ⟨u, hu, rfl⟩
  have e := Real.exp_pos (-lam ^ 2 * t)
  have hpow : 1 ≤ (1 + |lam|) ^ (m + 1) := one_le_pow₀ (by linarith [abs_nonneg lam])
  have hc1 : ContDiffAt ℝ m (fun u => freeHeatKernel t (u - v)) u :=
    ((hG.comp (contDiff_id.sub contDiff_const)).of_le (by simp)).contDiffAt
  have hc2 : ContDiffAt ℝ m (fun u => freeHeatKernel t (u + v)) u :=
    ((hG.comp (contDiff_id.add contDiff_const)).of_le (by simp)).contDiffAt
  rcases le_or_gt 0 lam with hl | hl
  · have hfun : (fun u => apsHeatKernel lam t u v) = fun u =>
        Real.exp (-lam ^ 2 * t) * (freeHeatKernel t (u - v) - freeHeatKernel t (u + v)) := by
      funext u
      simp only [apsHeatKernel, hl, ↓reduceIte, dirichletHeatKernel]
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hc1 hc2,
      iteratedDeriv_comp_sub_const, iteratedDeriv_comp_add_const, abs_mul, abs_of_pos e]
    calc Real.exp (-lam ^ 2 * t) * |iteratedDeriv m (freeHeatKernel t) (u - v) -
          iteratedDeriv m (freeHeatKernel t) (u + v)|
        ≤ Real.exp (-lam ^ 2 * t) * (S1 + S2) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add g1 g2)) e.le
      _ ≤ (S1 + S2 + CH) * (1 + |lam|) ^ (m + 1) * Real.exp (-lam ^ 2 * t) := by
          nlinarith [mul_nonneg (add_nonneg hS10 hS20) e.le, mul_nonneg hCH0 e.le]
  · have hfun : (fun u => apsHeatKernel lam t u v) = fun u =>
        Real.exp (-lam ^ 2 * t) * (freeHeatKernel t (u - v) + freeHeatKernel t (u + v)) -
          |lam| * robinTail t |lam| (u + v) := by
      funext u
      simp only [apsHeatKernel, not_le.mpr hl, ↓reduceIte, robinHeatKernel, robinTail]
      ring
    have hc3 : ContDiffAt ℝ m (fun u =>
        Real.exp (-lam ^ 2 * t) * (freeHeatKernel t (u - v) + freeHeatKernel t (u + v))) u :=
      (contDiff_const.mul (((hG.comp (contDiff_id.sub contDiff_const)).add
        (hG.comp (contDiff_id.add contDiff_const))).of_le (by simp))).contDiffAt
    have hc4 : ContDiffAt ℝ m (fun u => |lam| * robinTail t |lam| (u + v)) u :=
      (contDiff_const.mul (((contDiff_robinTail t |lam|).comp
        (contDiff_id.add contDiff_const)).of_le (by simp))).contDiffAt
    rw [hfun, iteratedDeriv_fun_sub hc3 hc4, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_add hc1 hc2,
      iteratedDeriv_comp_sub_const, iteratedDeriv_comp_add_const,
      iteratedDeriv_comp_add_const (f := robinTail t |lam|)]
    have h3 := hCH |lam| (abs_nonneg _) (u + v) ⟨u, hu, rfl⟩
    rw [sq_abs] at h3
    calc |Real.exp (-lam ^ 2 * t) * (iteratedDeriv m (freeHeatKernel t) (u - v) +
          iteratedDeriv m (freeHeatKernel t) (u + v)) -
          |lam| * iteratedDeriv m (robinTail t |lam|) (u + v)|
        ≤ Real.exp (-lam ^ 2 * t) * (S1 + S2) +
            |lam| * (CH * (1 + |lam|) ^ m * Real.exp (-lam ^ 2 * t)) := by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos e]
            exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add g1 g2)) e.le
          · rw [abs_mul, abs_abs]
            exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ ≤ (S1 + S2 + CH) * (1 + |lam|) ^ (m + 1) * Real.exp (-lam ^ 2 * t) := by
          rw [pow_succ (1 + |lam|) m]
          have ha := abs_nonneg lam
          have hpm : 1 ≤ (1 + |lam|) ^ m := one_le_pow₀ (by linarith)
          have h1 : Real.exp (-lam ^ 2 * t) * (S1 + S2) ≤
              (S1 + S2) * ((1 + |lam|) ^ m * (1 + |lam|)) * Real.exp (-lam ^ 2 * t) := by
            have : 1 ≤ (1 + |lam|) ^ m * (1 + |lam|) := by nlinarith
            nlinarith [mul_nonneg (add_nonneg hS10 hS20) e.le]
          have h2 : |lam| * (CH * (1 + |lam|) ^ m * Real.exp (-lam ^ 2 * t)) ≤
              CH * ((1 + |lam|) ^ m * (1 + |lam|)) * Real.exp (-lam ^ 2 * t) := by
            have hl1 : |lam| ≤ 1 + |lam| := by linarith
            have := mul_le_mul_of_nonneg_left hl1
              (mul_nonneg (mul_nonneg hCH0 (by positivity : (0:ℝ) ≤ (1 + |lam|) ^ m)) e.le)
            nlinarith
          have hr : (S1 + S2 + CH) * ((1 + |lam|) ^ m * (1 + |lam|)) * Real.exp (-lam ^ 2 * t) =
              (S1 + S2) * ((1 + |lam|) ^ m * (1 + |lam|)) * Real.exp (-lam ^ 2 * t) +
                CH * ((1 + |lam|) ^ m * (1 + |lam|)) * Real.exp (-lam ^ 2 * t) := by ring
          rw [hr]
          linarith [h1, h2]

end SpectralEta

namespace SpectralEta

theorem iteratedDeriv_iteratedDeriv' (f : ℝ → ℝ) (j : ℕ) :
    ∀ n : ℕ, iteratedDeriv n (iteratedDeriv j f) = iteratedDeriv (n + j) f
  | 0 => by simp
  | n + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_iteratedDeriv' f j n, show n + 1 + j = n + j + 1 by omega,
      iteratedDeriv_succ]

theorem norm_iteratedFDeriv_comp_neg (f : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    ‖iteratedFDeriv ℝ n (fun s => f (-s)) s‖ = |iteratedDeriv n f (-s)| := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_neg, norm_smul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs]

/-- **Cut-off kernel derivatives**: on a compact set of `s`,
`‖∂_s^m [ψ(-s) ∂_u^j k_λ(t, -s, v)]‖ ≤ K (1 + |λ|)^{m+j+1} e^{-λ² t}`, uniformly in `λ`. -/
theorem exists_norm_iteratedFDeriv_cutoffKernel_le {t : ℝ} (ht : 0 < t) (v : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (j m : ℕ) {L : Set ℝ} (hL : IsCompact L) :
    ∃ K, 0 ≤ K ∧ ∀ lam, ∀ s ∈ L,
      ‖iteratedFDeriv ℝ m (fun s => ψ (-s) * iteratedDeriv j (fun u => apsHeatKernel lam t u v) (-s))
        s‖ ≤ K * (1 + |lam|) ^ (m + j + 1) * Real.exp (-lam ^ 2 * t) := by
  have hL' : IsCompact (Neg.neg '' L) := hL.image continuous_neg
  have hψb : ∀ i : ℕ, ∃ B, 0 ≤ B ∧ ∀ s ∈ L, |iteratedDeriv i ψ (-s)| ≤ B := fun i => by
    obtain ⟨B, hB⟩ := hL'.exists_bound_of_continuousOn
      ((hψ.continuous_iteratedDeriv i (by simp)).continuousOn)
    exact ⟨max B 0, le_max_right _ _, fun s hs =>
      (Real.norm_eq_abs _ ▸ hB (-s) ⟨s, hs, rfl⟩).trans (le_max_left _ _)⟩
  have hkb : ∀ i : ℕ, ∃ C, 0 ≤ C ∧ ∀ lam, ∀ s ∈ L,
      |iteratedDeriv i (fun u => apsHeatKernel lam t u v) (-s)| ≤
        C * (1 + |lam|) ^ (i + 1) * Real.exp (-lam ^ 2 * t) := fun i => by
    obtain ⟨C, hC0, hC⟩ := exists_abs_iteratedDeriv_apsHeatKernel_le ht v i hL'
    exact ⟨C, hC0, fun lam s hs => hC lam (-s) ⟨s, hs, rfl⟩⟩
  choose B hB0 hB using hψb
  choose C hC0 hC using hkb
  refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B i * C (m - i + j),
    Finset.sum_nonneg fun i _ => by have := hB0 i; have := hC0 (m - i + j); positivity,
    fun lam s hs => ?_⟩
  have hf : ContDiff ℝ ∞ (fun s => ψ (-s)) := hψ.comp contDiff_neg
  have hg : ContDiff ℝ ∞ (fun s => iteratedDeriv j (fun u => apsHeatKernel lam t u v) (-s)) := by
    rw [iteratedDeriv_eq_iterate]
    exact ((contDiff_apsHeatKernel lam t v).iterate_deriv j).comp contDiff_neg
  have e := Real.exp_pos (-lam ^ 2 * t)
  have h1 : (1 : ℝ) ≤ 1 + |lam| := by linarith [abs_nonneg lam]
  refine (norm_iteratedFDeriv_mul_le hf hg s (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [norm_iteratedFDeriv_comp_neg ψ i s,
    norm_iteratedFDeriv_comp_neg (iteratedDeriv j fun u => apsHeatKernel lam t u v) (m - i) s,
    iteratedDeriv_iteratedDeriv']
  have hb := hB i s hs
  have hk := hC (m - i + j) lam s hs
  have hp : (1 + |lam|) ^ (m - i + j + 1) ≤ (1 + |lam|) ^ (m + j + 1) :=
    pow_le_pow_right₀ h1 (by omega)
  have hc0 := hC0 (m - i + j)
  have hb0 := hB0 i
  have hch : (0 : ℝ) ≤ m.choose i := Nat.cast_nonneg _
  calc (m.choose i : ℝ) * |iteratedDeriv i ψ (-s)| *
        |iteratedDeriv (m - i + j) (fun u => apsHeatKernel lam t u v) (-s)|
      ≤ (m.choose i : ℝ) * B i *
          (C (m - i + j) * (1 + |lam|) ^ (m - i + j + 1) * Real.exp (-lam ^ 2 * t)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb hch) hk (abs_nonneg _) (by positivity)
    _ ≤ (m.choose i : ℝ) * B i *
          (C (m - i + j) * (1 + |lam|) ^ (m + j + 1) * Real.exp (-lam ^ 2 * t)) := by
        gcongr
    _ = (m.choose i : ℝ) * B i * C (m - i + j) * (1 + |lam|) ^ (m + j + 1) *
          Real.exp (-lam ^ 2 * t) := by ring

end SpectralEta

end IndexTheory

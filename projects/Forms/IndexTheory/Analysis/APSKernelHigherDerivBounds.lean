import IndexTheory.Analysis.APSKernelDerivBounds
import IndexTheory.Analysis.APSHalfLineDerivativeBounds
import Mathlib.Analysis.Real.Pi.Bounds
import IndexTheory.Analysis.APSModeProfile

/-!
# Higher derivative bounds for the half-line APS heat kernels

Off-diagonal Gaussian bounds for up to three derivatives of the half-line APS heat kernels and for
the profile of the squared signature operator applied to the cut-off commutator.
-/
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace IndexTheory

namespace SpectralEta

/-- `|y|^m ≤ C e^{y²/8}`. -/
theorem exists_abs_pow_le_exp (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |y| ^ m ≤ C * Real.exp (y ^ 2 / 8) := by
  refine ⟨1 + 8 ^ m * m.factorial, by positivity, fun y => ?_⟩
  have hz : 0 ≤ y ^ 2 / 8 := by positivity
  have hpd := Real.pow_div_factorial_le_exp (x := y ^ 2 / 8) hz m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [div_le_iff₀ hf] at hpd
  have h1 : (y ^ 2) ^ m ≤ 8 ^ m * m.factorial * Real.exp (y ^ 2 / 8) := by
    have : (y ^ 2 / 8) ^ m = (y ^ 2) ^ m / 8 ^ m := div_pow _ _ _
    rw [this, div_le_iff₀ (by positivity)] at hpd
    linarith [hpd]
  have he : 1 ≤ Real.exp (y ^ 2 / 8) := Real.one_le_exp hz
  have hy : |y| ^ m ≤ 1 + (y ^ 2) ^ m := by
    rcases le_total |y| 1 with hle | hle
    · have : |y| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg y) hle
      have : 0 ≤ (y ^ 2) ^ m := by positivity
      linarith
    · have h2 : |y| ^ m ≤ (|y| ^ 2) ^ m := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hle (by omega)
      rw [sq_abs] at h2
      linarith
  calc |y| ^ m ≤ 1 + (y ^ 2) ^ m := hy
    _ ≤ 1 * Real.exp (y ^ 2 / 8) + 8 ^ m * m.factorial * Real.exp (y ^ 2 / 8) := by linarith
    _ = (1 + 8 ^ m * m.factorial) * Real.exp (y ^ 2 / 8) := by ring

/-- **Powers against a Gaussian**: `|x|^m e^{-x²/4t} ≤ C e^{-x²/8t}` for `0 < t ≤ 1`. -/
theorem exists_abs_pow_mul_gauss_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : ℝ,
    |x| ^ m * Real.exp (-x ^ 2 / (4 * t)) ≤ C * Real.exp (-x ^ 2 / (8 * t)) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_pow_le_exp m
  refine ⟨C, hC0, fun t ht ht1 x => ?_⟩
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  set y := x / Real.sqrt t
  have hxy : |x| = Real.sqrt t * |y| := by
    rw [abs_div, abs_of_pos hs]; field_simp
  have hy2 : y ^ 2 / 8 = x ^ 2 / (8 * t) := by
    simp only [y, div_pow, hsq]; ring
  have h1 : |x| ^ m ≤ |y| ^ m := by
    rw [hxy, mul_pow]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hs.le hs1)
  have hexp : Real.exp (x ^ 2 / (8 * t)) * Real.exp (-x ^ 2 / (4 * t)) =
      Real.exp (-x ^ 2 / (8 * t)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  calc |x| ^ m * Real.exp (-x ^ 2 / (4 * t)) ≤ (C * Real.exp (y ^ 2 / 8)) *
        Real.exp (-x ^ 2 / (4 * t)) :=
      mul_le_mul_of_nonneg_right (h1.trans (hC y)) (Real.exp_pos _).le
    _ = C * Real.exp (-x ^ 2 / (8 * t)) := by rw [hy2, mul_assoc, hexp]

/-- The second space derivative of the free heat kernel. -/
def freeHeatKernelD2 (t x : ℝ) : ℝ := (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * freeHeatKernel t x

/-- The third space derivative of the free heat kernel. -/
def freeHeatKernelD3 (t x : ℝ) : ℝ :=
  (-(x ^ 3) / (8 * t ^ 3) + 3 * x / (4 * t ^ 2)) * freeHeatKernel t x

theorem hasDerivAt_freeHeatKernelD1 {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => -(y / (2 * t)) * freeHeatKernel t y) (freeHeatKernelD2 t x) x := by
  have h : HasDerivAt (fun y => -(y / (2 * t)) * freeHeatKernel t y)
      (-(1 / (2 * t)) * freeHeatKernel t x + -(x / (2 * t)) * (-(x / (2 * t)) * freeHeatKernel t x))
      x := (((hasDerivAt_id x).div_const (2 * t)).neg).mul (hasDerivAt_freeHeatKernel ht x)
  refine h.congr_deriv ?_
  unfold freeHeatKernelD2
  field_simp
  ring

theorem hasDerivAt_freeHeatKernelD2 {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (freeHeatKernelD2 t) (freeHeatKernelD3 t x) x := by
  have hp : HasDerivAt (fun y : ℝ => y ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) (2 * x / (4 * t ^ 2)) x := by
    have := ((hasDerivAt_pow 2 x).div_const (4 * t ^ 2)).sub_const (1 / (2 * t))
    convert this using 1
    push_cast; ring
  have h : HasDerivAt (fun y => (y ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * freeHeatKernel t y)
      (2 * x / (4 * t ^ 2) * freeHeatKernel t x +
        (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * (-(x / (2 * t)) * freeHeatKernel t x)) x :=
    hp.mul (hasDerivAt_freeHeatKernel ht x)
  refine h.congr_deriv ?_
  unfold freeHeatKernelD3
  field_simp
  ring

/-- **Gaussian bounds for the free heat kernel and its first three space derivatives**,
`0 < t ≤ 1`: each is `≤ C (1/t)^{j+1} e^{-x²/8t}`. -/
theorem exists_abs_freeHeatKernelD_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : ℝ,
    |freeHeatKernel t x| ≤ C * (1 / t) * Real.exp (-x ^ 2 / (8 * t)) ∧
    |-(x / (2 * t)) * freeHeatKernel t x| ≤ C * (1 / t) ^ 2 * Real.exp (-x ^ 2 / (8 * t)) ∧
    |freeHeatKernelD2 t x| ≤ C * (1 / t) ^ 3 * Real.exp (-x ^ 2 / (8 * t)) ∧
    |freeHeatKernelD3 t x| ≤ C * (1 / t) ^ 4 * Real.exp (-x ^ 2 / (8 * t)) := by
  obtain ⟨C0, h00, h0⟩ := exists_abs_pow_mul_gauss_le 0
  obtain ⟨C1, h10, h1⟩ := exists_abs_pow_mul_gauss_le 1
  obtain ⟨C2, h20, h2⟩ := exists_abs_pow_mul_gauss_le 2
  obtain ⟨C3, h30, h3⟩ := exists_abs_pow_mul_gauss_le 3
  refine ⟨C0 + C1 + C2 + C3, by positivity, fun t ht ht1 x => ?_⟩
  set G := Real.exp (-x ^ 2 / (8 * t))
  set E := Real.exp (-x ^ 2 / (4 * t))
  set u := 1 / t with hu
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have h1t : (1 : ℝ) ≤ u := by rw [hu, le_div_iff₀ ht]; linarith
  have hsq : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  set w := 1 / Real.sqrt (4 * Real.pi * t)
  have hw0 : 0 ≤ w := by positivity
  have hinv : w ≤ u := by
    simp only [w, hu]
    rw [div_le_div_iff₀ hsq ht, one_mul, one_mul]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have key : ∀ P B : ℝ, |P| * E ≤ B → |P * freeHeatKernel t x| ≤ B * u := by
    intro P B hPB
    have hF : freeHeatKernel t x = E * w := by simp only [freeHeatKernel, w]; ring
    rw [hF, abs_mul, abs_mul, abs_of_nonneg hE, abs_of_nonneg hw0, ← mul_assoc]
    exact mul_le_mul hPB hinv hw0 ((mul_nonneg (abs_nonneg _) hE).trans hPB)
  have b0 := h0 t ht ht1 x
  have b1 := h1 t ht ht1 x
  have b2 := h2 t ht ht1 x
  have b3 := h3 t ht ht1 x
  simp only [pow_zero, one_mul, pow_one] at b0 b1
  rw [sq_abs] at b2
  have ht' : t ≠ 0 := ht.ne'
  have hu2 : u ≤ u ^ 2 := by nlinarith
  have hu3 : u ^ 2 ≤ u ^ 3 := by nlinarith
  have hu4 : u ^ 3 ≤ u ^ 4 := by nlinarith
  have hS : C0 + C1 + C2 + C3 ≥ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key 1 (C0 * G) (by rw [abs_one, one_mul]; exact b0)
    rw [one_mul] at this
    calc |freeHeatKernel t x| ≤ C0 * G * u := this
      _ = C0 * u * G := by ring
      _ ≤ (C0 + C1 + C2 + C3) * u * G := by
          apply mul_le_mul_of_nonneg_right _ hG
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          linarith
  · have hP : |-(x / (2 * t))| * E ≤ C1 * G * u := by
      rw [abs_neg, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * t)]
      have e : |x| / (2 * t) * E = (|x| * E) * (u / 2) := by rw [hu]; field_simp
      rw [e]
      calc |x| * E * (u / 2) ≤ (C1 * G) * (u / 2) :=
            mul_le_mul_of_nonneg_right b1 (by linarith)
        _ ≤ C1 * G * u := by nlinarith [mul_nonneg h10 hG]
    have := key _ _ hP
    calc _ ≤ C1 * G * u * u := this
      _ = C1 * u ^ 2 * G := by ring
      _ ≤ (C0 + C1 + C2 + C3) * u ^ 2 * G := by
          apply mul_le_mul_of_nonneg_right _ hG
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
  · have hP : |x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| * E ≤ (C2 + C0) * G * u ^ 2 := by
      have habs : |x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| ≤ x ^ 2 * (u ^ 2 / 4) + u / 2 := by
        have e1 : x ^ 2 / (4 * t ^ 2) = x ^ 2 * (u ^ 2 / 4) := by rw [hu]; field_simp
        have e2 : 1 / (2 * t) = u / 2 := by rw [hu]; field_simp
        rw [e1, e2]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      calc |x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| * E ≤ (x ^ 2 * (u ^ 2 / 4) + u / 2) * E :=
            mul_le_mul_of_nonneg_right habs hE
        _ = (x ^ 2 * E) * (u ^ 2 / 4) + E * (u / 2) := by ring
        _ ≤ (C2 * G) * (u ^ 2 / 4) + (C0 * G) * (u / 2) := by gcongr
        _ ≤ (C2 + C0) * G * u ^ 2 := by nlinarith [mul_nonneg h20 hG, mul_nonneg h00 hG]
    have := key _ _ hP
    unfold freeHeatKernelD2
    calc _ ≤ (C2 + C0) * G * u ^ 2 * u := this
      _ = (C2 + C0) * u ^ 3 * G := by ring
      _ ≤ (C0 + C1 + C2 + C3) * u ^ 3 * G := by
          apply mul_le_mul_of_nonneg_right _ hG
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
  · have hP : |-(x ^ 3) / (8 * t ^ 3) + 3 * x / (4 * t ^ 2)| * E ≤ (C3 + C1) * G * u ^ 3 := by
      have habs : |-(x ^ 3) / (8 * t ^ 3) + 3 * x / (4 * t ^ 2)| ≤
          |x| ^ 3 * (u ^ 3 / 8) + |x| * (3 * u ^ 2 / 4) := by
        have e1 : -(x ^ 3) / (8 * t ^ 3) = -(x ^ 3) * (u ^ 3 / 8) := by rw [hu]; field_simp
        have e2 : 3 * x / (4 * t ^ 2) = x * (3 * u ^ 2 / 4) := by rw [hu]; field_simp
        rw [e1, e2]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_neg, abs_pow, abs_of_nonneg (by positivity : (0:ℝ) ≤ u ^ 3 / 8),
          abs_of_nonneg (by positivity : (0:ℝ) ≤ 3 * u ^ 2 / 4)]
      calc |-(x ^ 3) / (8 * t ^ 3) + 3 * x / (4 * t ^ 2)| * E ≤
            (|x| ^ 3 * (u ^ 3 / 8) + |x| * (3 * u ^ 2 / 4)) * E :=
            mul_le_mul_of_nonneg_right habs hE
        _ = (|x| ^ 3 * E) * (u ^ 3 / 8) + (|x| * E) * (3 * u ^ 2 / 4) := by ring
        _ ≤ (C3 * G) * (u ^ 3 / 8) + (C1 * G) * (3 * u ^ 2 / 4) := by gcongr
        _ ≤ (C3 + C1) * G * u ^ 3 := by
            nlinarith [mul_nonneg h30 hG, mul_nonneg h10 hG,
              mul_le_mul_of_nonneg_left hu3 (mul_nonneg h10 hG)]
    have := key _ _ hP
    unfold freeHeatKernelD3
    calc _ ≤ (C3 + C1) * G * u ^ 3 * u := this
      _ = (C3 + C1) * u ^ 4 * G := by ring
      _ ≤ (C0 + C1 + C2 + C3) * u ^ 4 * G := by
          apply mul_le_mul_of_nonneg_right _ hG
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith

end SpectralEta

namespace SpectralEta

/-- `e^{aw} e^{-(w/2√t + a√t)²} = e^{-a²t} e^{-w²/4t}`. -/
theorem exp_mul_exp_robinArg {t : ℝ} (ht : 0 < t) (a w : ℝ) :
    Real.exp (a * w) * Real.exp (-(w / (2 * Real.sqrt t) + a * Real.sqrt t) ^ 2) =
      Real.exp (-a ^ 2 * t) * Real.exp (-w ^ 2 / (4 * t)) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ t = r ^ 2 := ⟨Real.sqrt t, Real.sqrt_pos.mpr ht,
    (Real.sq_sqrt ht.le).symm⟩
  rw [Real.sqrt_sq hr.le, ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- **Gaussian bound for the Robin tail**: `|H_a(w)| ≤ 2 e^{-a²t} e^{-w²/4t}` for `a, w ≥ 0`. -/
theorem abs_robinTail_le {t : ℝ} (ht : 0 < t) {a w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) :
    |robinTail t a w| ≤ 2 * Real.exp (-a ^ 2 * t) * Real.exp (-w ^ 2 / (4 * t)) := by
  have hz : 0 ≤ w / (2 * Real.sqrt t) + a * Real.sqrt t := by positivity
  unfold robinTail
  rw [abs_mul, Real.abs_exp, abs_of_nonneg (erfc_nonneg _)]
  calc Real.exp (a * w) * erfc (w / (2 * Real.sqrt t) + a * Real.sqrt t)
      ≤ Real.exp (a * w) * (2 * Real.exp (-(w / (2 * Real.sqrt t) + a * Real.sqrt t) ^ 2)) :=
        mul_le_mul_of_nonneg_left (erfc_le _ hz) (Real.exp_pos _).le
    _ = 2 * (Real.exp (a * w) * Real.exp (-(w / (2 * Real.sqrt t) + a * Real.sqrt t) ^ 2)) := by
        ring
    _ = 2 * Real.exp (-a ^ 2 * t) * Real.exp (-w ^ 2 / (4 * t)) := by
        rw [exp_mul_exp_robinArg ht]; ring

/-- First derivative of the Robin tail. -/
def robinTailD1 (t a w : ℝ) : ℝ := a * robinTail t a w - 2 * Real.exp (-a ^ 2 * t) * freeHeatKernel t w

/-- Second derivative of the Robin tail. -/
def robinTailD2 (t a w : ℝ) : ℝ :=
  a * robinTailD1 t a w - 2 * Real.exp (-a ^ 2 * t) * (-(w / (2 * t)) * freeHeatKernel t w)

/-- Third derivative of the Robin tail. -/
def robinTailD3 (t a w : ℝ) : ℝ :=
  a * robinTailD2 t a w - 2 * Real.exp (-a ^ 2 * t) * freeHeatKernelD2 t w

theorem hasDerivAt_robinTailD1 {t : ℝ} (ht : 0 < t) (a w : ℝ) :
    HasDerivAt (robinTailD1 t a) (robinTailD2 t a w) w := by
  have h := ((hasDerivAt_robinTail ht a w).const_mul a).sub
    ((hasDerivAt_freeHeatKernel ht w).const_mul (2 * Real.exp (-a ^ 2 * t)))
  exact h.congr_deriv (by unfold robinTailD2 robinTailD1; ring)

theorem hasDerivAt_robinTailD2 {t : ℝ} (ht : 0 < t) (a w : ℝ) :
    HasDerivAt (robinTailD2 t a) (robinTailD3 t a w) w := by
  have h := ((hasDerivAt_robinTailD1 ht a w).const_mul a).sub
    ((hasDerivAt_freeHeatKernelD1 ht w).const_mul (2 * Real.exp (-a ^ 2 * t)))
  exact h.congr_deriv (by unfold robinTailD3; ring)

/-- Coefficient recursion for the Robin tail bounds. -/
theorem robinTail_coef_step {a u C CF : ℝ} (ha : 0 ≤ a) (hu : 1 ≤ u) (hCF : 0 ≤ CF)
    (hC : 2 * CF ≤ C) (k : ℕ) :
    a * (C * (a + 1) ^ k * u ^ k) + 2 * CF * u ^ (k + 1) ≤ C * (a + 1) ^ (k + 1) * u ^ (k + 1) := by
  have hC0 : 0 ≤ C := by linarith
  have hak : 1 ≤ (a + 1) ^ k := one_le_pow₀ (by linarith)
  have huk : 0 ≤ u ^ k := pow_nonneg (by linarith) k
  set X := C * (a + 1) ^ k * u ^ k with hX
  have hX0 : 0 ≤ X := by positivity
  have g1 : 2 * CF * u ^ (k + 1) ≤ X * u := by
    have e : X * u = C * (a + 1) ^ k * u ^ (k + 1) := by rw [hX, pow_succ]; ring
    rw [e]
    have hu1 : 0 ≤ u ^ (k + 1) := pow_nonneg (by linarith) _
    calc 2 * CF * u ^ (k + 1) ≤ C * u ^ (k + 1) := mul_le_mul_of_nonneg_right hC hu1
      _ ≤ C * ((a + 1) ^ k * u ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu1 hak) hC0
      _ = C * (a + 1) ^ k * u ^ (k + 1) := by ring
  have g2 : a * X + X * u ≤ C * (a + 1) ^ (k + 1) * u ^ (k + 1) := by
    have e : C * (a + 1) ^ (k + 1) * u ^ (k + 1) = X * a * u + X * u := by
      rw [hX, pow_succ, pow_succ]; ring
    rw [e]
    nlinarith [mul_nonneg hX0 ha, mul_le_mul_of_nonneg_left hu (mul_nonneg hX0 ha)]
  linarith

/-- **Gaussian bounds for the Robin tail derivatives**, `a, w ≥ 0`, `0 < t ≤ 1`:
`|∂^j H_a(w)| ≤ C (a + 1)^j (1/t)^j e^{-a²t} e^{-w²/8t}`. -/
theorem exists_abs_robinTailD_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ a w : ℝ,
    0 ≤ a → 0 ≤ w →
    |robinTail t a w| ≤ C * Real.exp (-a ^ 2 * t) * Real.exp (-w ^ 2 / (8 * t)) ∧
    |robinTailD1 t a w| ≤ C * (a + 1) * (1 / t) * Real.exp (-a ^ 2 * t) *
      Real.exp (-w ^ 2 / (8 * t)) ∧
    |robinTailD2 t a w| ≤ C * (a + 1) ^ 2 * (1 / t) ^ 2 * Real.exp (-a ^ 2 * t) *
      Real.exp (-w ^ 2 / (8 * t)) ∧
    |robinTailD3 t a w| ≤ C * (a + 1) ^ 3 * (1 / t) ^ 3 * Real.exp (-a ^ 2 * t) *
      Real.exp (-w ^ 2 / (8 * t)) := by
  obtain ⟨CF, hCF0, hCF⟩ := exists_abs_freeHeatKernelD_le
  set C := 2 + 2 * CF
  refine ⟨C, by positivity, fun t ht ht1 a w ha hw => ?_⟩
  set G := Real.exp (-w ^ 2 / (8 * t))
  set E := Real.exp (-a ^ 2 * t)
  set u := 1 / t with hu
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have h1u : (1 : ℝ) ≤ u := by rw [hu, le_div_iff₀ ht]; linarith
  have hC : 2 ≤ C := by simp only [C]; linarith
  have hC' : 2 * CF ≤ C := by simp only [C]; linarith
  obtain ⟨f0, f1, f2, -⟩ := hCF t ht ht1 w
  have h48 : Real.exp (-w ^ 2 / (4 * t)) ≤ G := by
    rw [Real.exp_le_exp]
    have : w ^ 2 / (8 * t) ≤ w ^ 2 / (4 * t) :=
      div_le_div_of_nonneg_left (sq_nonneg w) (by positivity) (by linarith)
    rw [neg_div, neg_div]; linarith
  have step : ∀ (X Y : ℝ) (k : ℕ), |X| ≤ C * (a + 1) ^ k * u ^ k * E * G →
      |Y| ≤ CF * u ^ (k + 1) * G →
      |a * X - 2 * E * Y| ≤ C * (a + 1) ^ (k + 1) * u ^ (k + 1) * E * G := by
    intro X Y k hX hY
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_mul, abs_of_nonneg hE, abs_two]
    have hc := robinTail_coef_step ha h1u hCF0 hC' k
    have hEG : 0 ≤ E * G := mul_nonneg hE hG
    calc a * |X| + 2 * E * |Y| ≤ a * (C * (a + 1) ^ k * u ^ k * E * G) +
          2 * E * (CF * u ^ (k + 1) * G) := by gcongr
      _ = (a * (C * (a + 1) ^ k * u ^ k) + 2 * CF * u ^ (k + 1)) * (E * G) := by ring
      _ ≤ (C * (a + 1) ^ (k + 1) * u ^ (k + 1)) * (E * G) := mul_le_mul_of_nonneg_right hc hEG
      _ = C * (a + 1) ^ (k + 1) * u ^ (k + 1) * E * G := by ring
  have b0 : |robinTail t a w| ≤ C * (a + 1) ^ 0 * u ^ 0 * E * G := by
    rw [pow_zero, pow_zero, mul_one, mul_one]
    refine (abs_robinTail_le ht ha hw).trans ?_
    calc 2 * E * Real.exp (-w ^ 2 / (4 * t)) ≤ 2 * E * G := by gcongr
      _ ≤ C * E * G := by gcongr
  have b1 := step _ _ 0 b0 (by rw [zero_add, pow_one]; exact f0)
  have b2 := step _ _ 1 b1 (by rw [show 1 + 1 = 2 from rfl]; exact f1)
  have b3 := step _ _ 2 b2 (by rw [show 2 + 1 = 3 from rfl]; exact f2)
  have e1 : robinTailD1 t a w = a * robinTail t a w - 2 * E * freeHeatKernel t w := rfl
  have e2 : robinTailD2 t a w =
      a * robinTailD1 t a w - 2 * E * (-(w / (2 * t)) * freeHeatKernel t w) := rfl
  have e3 : robinTailD3 t a w = a * robinTailD2 t a w - 2 * E * freeHeatKernelD2 t w := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert b0 using 1; ring
  · rw [e1]; convert b1 using 1; ring
  · rw [e2, e1]; convert b2 using 1
  · rw [e3, e2, e1]; convert b3 using 1

end SpectralEta

namespace SpectralEta

/-- `∂_u` of the APS mode kernel, through the free kernel and the Robin tail. -/
def apsK1 (lam t u v : ℝ) : ℝ :=
  if 0 ≤ lam then Real.exp (-(lam ^ 2) * t) *
      (-((u - v) / (2 * t)) * freeHeatKernel t (u - v) - -((u + v) / (2 * t)) * freeHeatKernel t (u + v))
  else Real.exp (-(lam ^ 2) * t) *
      (-((u - v) / (2 * t)) * freeHeatKernel t (u - v) + -((u + v) / (2 * t)) * freeHeatKernel t (u + v)) -
    |lam| * robinTailD1 t |lam| (u + v)

/-- `∂_u²` of the APS mode kernel. -/
def apsK2 (lam t u v : ℝ) : ℝ :=
  if 0 ≤ lam then Real.exp (-(lam ^ 2) * t) * (freeHeatKernelD2 t (u - v) - freeHeatKernelD2 t (u + v))
  else Real.exp (-(lam ^ 2) * t) * (freeHeatKernelD2 t (u - v) + freeHeatKernelD2 t (u + v)) -
    |lam| * robinTailD2 t |lam| (u + v)

/-- `∂_u³` of the APS mode kernel. -/
def apsK3 (lam t u v : ℝ) : ℝ :=
  if 0 ≤ lam then Real.exp (-(lam ^ 2) * t) * (freeHeatKernelD3 t (u - v) - freeHeatKernelD3 t (u + v))
  else Real.exp (-(lam ^ 2) * t) * (freeHeatKernelD3 t (u - v) + freeHeatKernelD3 t (u + v)) -
    |lam| * robinTailD3 t |lam| (u + v)

theorem apsHeatKernel_eq_tail (lam t u v : ℝ) :
    apsHeatKernel lam t u v = if 0 ≤ lam then
      Real.exp (-(lam ^ 2) * t) * (freeHeatKernel t (u - v) - freeHeatKernel t (u + v))
    else Real.exp (-(lam ^ 2) * t) * (freeHeatKernel t (u - v) + freeHeatKernel t (u + v)) -
      |lam| * robinTail t |lam| (u + v) := by
  unfold apsHeatKernel dirichletHeatKernel robinHeatKernel robinTail
  split_ifs <;> ring

theorem hasDerivAt_apsHeatKernel_K1 (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    HasDerivAt (fun w => apsHeatKernel lam t w v) (apsK1 lam t u v) u := by
  have h1 := (hasDerivAt_freeHeatKernel ht (u - v)).comp_sub_const u v
  have h2 := (hasDerivAt_freeHeatKernel ht (u + v)).comp_add_const u v
  have h3 := (hasDerivAt_robinTail ht |lam| (u + v)).comp_add_const u v
  simp only [apsHeatKernel_eq_tail]
  unfold apsK1
  split_ifs with hl
  · exact (h1.sub h2).const_mul _
  · exact ((h1.add h2).const_mul _).sub (h3.const_mul |lam|)

theorem hasDerivAt_apsK1 (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    HasDerivAt (fun w => apsK1 lam t w v) (apsK2 lam t u v) u := by
  have h1 := (hasDerivAt_freeHeatKernelD1 ht (u - v)).comp_sub_const u v
  have h2 := (hasDerivAt_freeHeatKernelD1 ht (u + v)).comp_add_const u v
  have h3 := (hasDerivAt_robinTailD1 ht |lam| (u + v)).comp_add_const u v
  unfold apsK1 apsK2
  split_ifs with hl
  · exact (h1.sub h2).const_mul _
  · exact ((h1.add h2).const_mul _).sub (h3.const_mul |lam|)

theorem hasDerivAt_apsK2 (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    HasDerivAt (fun w => apsK2 lam t w v) (apsK3 lam t u v) u := by
  have h1 := (hasDerivAt_freeHeatKernelD2 ht (u - v)).comp_sub_const u v
  have h2 := (hasDerivAt_freeHeatKernelD2 ht (u + v)).comp_add_const u v
  have h3 := (hasDerivAt_robinTailD2 ht |lam| (u + v)).comp_add_const u v
  unfold apsK2 apsK3
  split_ifs with hl
  · exact (h1.sub h2).const_mul _
  · exact ((h1.add h2).const_mul _).sub (h3.const_mul |lam|)

/-- **Off-diagonal Gaussian bounds for `k_λ` and its first three `u`-derivatives**, uniform in
`λ` up to `(|λ| + 1)^{j+1}`: for `u, v ≥ 0`, `0 < t ≤ 1`,
`|∂_u^j k_λ(t,u,v)| ≤ C (|λ| + 1)^{j+1} (1/t)^{j+1} e^{-λ²t} e^{-(u-v)²/8t}`. -/
theorem exists_abs_apsK_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ lam u v : ℝ,
    0 ≤ u → 0 ≤ v →
    |apsHeatKernel lam t u v| ≤ C * (|lam| + 1) * (1 / t) * Real.exp (-(lam ^ 2) * t) *
      Real.exp (-(u - v) ^ 2 / (8 * t)) ∧
    |apsK1 lam t u v| ≤ C * (|lam| + 1) ^ 2 * (1 / t) ^ 2 * Real.exp (-(lam ^ 2) * t) *
      Real.exp (-(u - v) ^ 2 / (8 * t)) ∧
    |apsK2 lam t u v| ≤ C * (|lam| + 1) ^ 3 * (1 / t) ^ 3 * Real.exp (-(lam ^ 2) * t) *
      Real.exp (-(u - v) ^ 2 / (8 * t)) ∧
    |apsK3 lam t u v| ≤ C * (|lam| + 1) ^ 4 * (1 / t) ^ 4 * Real.exp (-(lam ^ 2) * t) *
      Real.exp (-(u - v) ^ 2 / (8 * t)) := by
  obtain ⟨CF, hCF0, hCF⟩ := exists_abs_freeHeatKernelD_le
  obtain ⟨CR, hCR0, hCR⟩ := exists_abs_robinTailD_le
  refine ⟨2 * CF + CR, by positivity, fun t ht ht1 lam u v hu hv => ?_⟩
  set G := Real.exp (-(u - v) ^ 2 / (8 * t))
  set G' := Real.exp (-(u + v) ^ 2 / (8 * t))
  set E := Real.exp (-(lam ^ 2) * t)
  set w := 1 / t with hw
  set L := |lam| + 1
  have hL : 1 ≤ L := by simp only [L]; linarith [abs_nonneg lam]
  have hw1 : 1 ≤ w := by rw [hw, le_div_iff₀ ht]; linarith
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have hGG : G' ≤ G := by
    rw [Real.exp_le_exp, div_le_div_iff_of_pos_right (by linarith)]
    nlinarith [mul_nonneg hu hv]
  have hEa : Real.exp (-|lam| ^ 2 * t) = E := by rw [sq_abs]
  obtain ⟨a0, a1, a2, a3⟩ := hCF t ht ht1 (u - v)
  obtain ⟨b0, b1, b2, b3⟩ := hCF t ht ht1 (u + v)
  obtain ⟨r0, r1, r2, r3⟩ := hCR t ht ht1 |lam| (u + v) (abs_nonneg _) (by linarith)
  rw [hEa] at r0 r1 r2 r3
  -- the generic estimate for one derivative order
  have gen : ∀ (j : ℕ) (A B H : ℝ), |A| ≤ CF * w ^ (j + 1) * G → |B| ≤ CF * w ^ (j + 1) * G' →
      |H| ≤ CR * L ^ j * w ^ j * E * G' →
      (|E * (A - B)| ≤ (2 * CF + CR) * L ^ (j + 1) * w ^ (j + 1) * E * G ∧
        |E * (A + B) - |lam| * H| ≤ (2 * CF + CR) * L ^ (j + 1) * w ^ (j + 1) * E * G) := by
    intro j A B H hA hB hH
    have hwj : 1 ≤ w ^ (j + 1) := one_le_pow₀ hw1
    have hLj : 1 ≤ L ^ (j + 1) := one_le_pow₀ hL
    have hB' : |B| ≤ CF * w ^ (j + 1) * G := hB.trans (by gcongr)
    have hH' : |lam| * |H| ≤ CR * L ^ (j + 1) * w ^ (j + 1) * E * G := by
      have hl : |lam| ≤ L := by simp only [L]; linarith
      have hwj' : w ^ j ≤ w ^ (j + 1) := pow_le_pow_right₀ hw1 (by omega)
      calc |lam| * |H| ≤ L * (CR * L ^ j * w ^ j * E * G') :=
            mul_le_mul hl hH (abs_nonneg _) (by linarith)
        _ = CR * L ^ (j + 1) * w ^ j * E * G' := by rw [pow_succ]; ring
        _ ≤ CR * L ^ (j + 1) * w ^ (j + 1) * E * G := by gcongr
    have hsum : CF * w ^ (j + 1) * G + CF * w ^ (j + 1) * G ≤
        2 * CF * L ^ (j + 1) * w ^ (j + 1) * G := by
      have : 0 ≤ CF * w ^ (j + 1) * G := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hLj this]
    constructor
    · rw [abs_mul, abs_of_nonneg hE]
      calc E * |A - B| ≤ E * (|A| + |B|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hE
        _ ≤ E * (CF * w ^ (j + 1) * G + CF * w ^ (j + 1) * G) := by gcongr
        _ ≤ E * (2 * CF * L ^ (j + 1) * w ^ (j + 1) * G) := mul_le_mul_of_nonneg_left hsum hE
        _ ≤ (2 * CF + CR) * L ^ (j + 1) * w ^ (j + 1) * E * G := by
            have : 0 ≤ CR * L ^ (j + 1) * w ^ (j + 1) * E * G := by positivity
            nlinarith
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hE, abs_mul, abs_abs]
      calc E * |A + B| + |lam| * |H| ≤ E * (|A| + |B|) + CR * L ^ (j + 1) * w ^ (j + 1) * E * G :=
            add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) hE) hH'
        _ ≤ E * (2 * CF * L ^ (j + 1) * w ^ (j + 1) * G) +
            CR * L ^ (j + 1) * w ^ (j + 1) * E * G := by
            gcongr
            exact (add_le_add hA hB').trans hsum
        _ = (2 * CF + CR) * L ^ (j + 1) * w ^ (j + 1) * E * G := by ring
  have g0 := gen 0 _ _ _ (by rw [zero_add, pow_one]; exact a0) (by rw [zero_add, pow_one]; exact b0)
    (by rw [pow_zero, pow_zero, mul_one, mul_one]; exact r0)
  have g1 := gen 1 _ _ _ a1 b1 (by rw [pow_one, pow_one]; exact r1)
  have g2 := gen 2 _ _ _ a2 b2 r2
  have g3 := gen 3 _ _ _ a3 b3 r3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [apsHeatKernel_eq_tail]
    split_ifs
    · convert g0.1 using 1; ring
    · convert g0.2 using 1; ring
  · unfold apsK1
    split_ifs
    · convert g1.1 using 1
    · convert g1.2 using 1
  · unfold apsK2
    split_ifs
    · convert g2.1 using 1
    · convert g2.2 using 1
  · unfold apsK3
    split_ifs
    · convert g3.1 using 1
    · convert g3.2 using 1

end SpectralEta

namespace SpectralEta

theorem deriv_apsHeatKernel_eq_K1 (lam : ℝ) {t : ℝ} (ht : 0 < t) (v : ℝ) :
    deriv (fun u => apsHeatKernel lam t u v) = fun u => apsK1 lam t u v :=
  funext fun u => (hasDerivAt_apsHeatKernel_K1 lam ht u v).deriv

/-- Product rule through the reflection `s ↦ -s`. -/
theorem hasDerivAt_refl_mul {A B A' B' : ℝ → ℝ} (hA : ∀ x, HasDerivAt A (A' x) x)
    (hB : ∀ x, HasDerivAt B (B' x) x) (s : ℝ) :
    HasDerivAt (fun s => A (-s) * B (-s)) (-(A' (-s) * B (-s) + A (-s) * B' (-s))) s := by
  have hn : HasDerivAt (fun s : ℝ => -s) (-1) s := (hasDerivAt_id s).neg
  have h := ((hA (-s)).comp s hn).mul ((hB (-s)).comp s hn)
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-- **The `D²`-profile of the cut-off commutator, explicitly**: with `ψⱼ = ψ^{(j)}` and
`Kⱼ = ∂_u^j k_λ(t, ·, v)`, `-f″ + λ² f` for `f = modeCommutator ψ λ v t` equals
`-(ψ₄K₀ + 4ψ₃K₁ + 5ψ₂K₂ + 2ψ₁K₃)(-s) + λ² (ψ₂K₀ + 2ψ₁K₁)(-s)`. -/
theorem modeCommutator_D2_eq {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam v : ℝ) {t : ℝ} (ht : 0 < t)
    (s : ℝ) :
    -deriv (deriv (modeCommutator ψ lam v t)) s + lam ^ 2 * modeCommutator ψ lam v t s =
      -(deriv^[4] ψ (-s) * apsHeatKernel lam t (-s) v + 4 * deriv^[3] ψ (-s) * apsK1 lam t (-s) v +
        5 * deriv^[2] ψ (-s) * apsK2 lam t (-s) v + 2 * deriv^[1] ψ (-s) * apsK3 lam t (-s) v) +
      lam ^ 2 * (deriv^[2] ψ (-s) * apsHeatKernel lam t (-s) v +
        2 * deriv^[1] ψ (-s) * apsK1 lam t (-s) v) := by
  have hd : ∀ j : ℕ, ∀ x, HasDerivAt (deriv^[j] ψ) (deriv^[j + 1] ψ x) x := fun j x => by
    have := (((hψ.iterate_deriv j).differentiable (by simp)).differentiableAt (x := x)).hasDerivAt
    rwa [← Function.iterate_succ_apply' deriv j ψ] at this
  have hK0 : ∀ x, HasDerivAt (fun u => apsHeatKernel lam t u v) (apsK1 lam t x v) x :=
    fun x => hasDerivAt_apsHeatKernel_K1 lam ht x v
  have hK1 : ∀ x, HasDerivAt (fun u => apsK1 lam t u v) (apsK2 lam t x v) x :=
    fun x => hasDerivAt_apsK1 lam ht x v
  have hK2 : ∀ x, HasDerivAt (fun u => apsK2 lam t u v) (apsK3 lam t x v) x :=
    fun x => hasDerivAt_apsK2 lam ht x v
  -- f and its first derivative
  have hf : modeCommutator ψ lam v t = fun s =>
      deriv^[2] ψ (-s) * apsHeatKernel lam t (-s) v + 2 * (deriv^[1] ψ (-s) * apsK1 lam t (-s) v) := by
    funext s
    unfold modeCommutator
    rw [deriv_apsHeatKernel_eq_K1 lam ht v]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    ring
  set f1 : ℝ → ℝ := fun s => -(deriv^[3] ψ (-s) * apsHeatKernel lam t (-s) v +
      deriv^[2] ψ (-s) * apsK1 lam t (-s) v) +
    2 * -(deriv^[2] ψ (-s) * apsK1 lam t (-s) v + deriv^[1] ψ (-s) * apsK2 lam t (-s) v)
  have hf1 : ∀ s, HasDerivAt (modeCommutator ψ lam v t) (f1 s) s := fun s => by
    rw [hf]
    exact (hasDerivAt_refl_mul (hd 2) hK0 s).add ((hasDerivAt_refl_mul (hd 1) hK1 s).const_mul 2)
  set f2 : ℝ → ℝ := fun s =>
    deriv^[4] ψ (-s) * apsHeatKernel lam t (-s) v + 4 * deriv^[3] ψ (-s) * apsK1 lam t (-s) v +
      5 * deriv^[2] ψ (-s) * apsK2 lam t (-s) v + 2 * deriv^[1] ψ (-s) * apsK3 lam t (-s) v
  have hf2 : ∀ s, HasDerivAt f1 (f2 s) s := fun s => by
    have e1 := hasDerivAt_refl_mul (hd 3) hK0 s
    have e2 := hasDerivAt_refl_mul (hd 2) hK1 s
    have e3 := hasDerivAt_refl_mul (hd 2) hK1 s
    have e4 := hasDerivAt_refl_mul (hd 1) hK2 s
    have h := ((e1.add e2).neg).add (((e3.add e4).neg).const_mul 2)
    refine h.congr_deriv ?_
    simp only [f2]
    ring
  have hD1 : deriv (modeCommutator ψ lam v t) = f1 := funext fun s => (hf1 s).deriv
  have hD2 : deriv f1 = f2 := funext fun s => (hf2 s).deriv
  rw [hD1, hD2, hf]
  simp only [f2]
  ring

end SpectralEta

namespace SpectralEta

/-- **Gaussian bound for the `D²`-profile of the cut-off commutator**: for a smooth cut-off with
bounded derivatives, `u = -s ≥ 0`, `v ≥ 0`, `0 < t ≤ 1`,
`|-f″ + λ² f| ≤ C (|λ| + 1)^4 (1/t)^4 e^{-λ²t} e^{-(u-v)²/8t}`, and the profile vanishes where
`ψ′, …, ψ⁗` vanish. -/
theorem exists_abs_modeCommutator_D2_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {B : ℝ}
    (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ lam v s : ℝ, 0 ≤ -s → 0 ≤ v →
      |-deriv (deriv (modeCommutator ψ lam v t)) s + lam ^ 2 * modeCommutator ψ lam v t s| ≤
        C * (|lam| + 1) ^ 4 * (1 / t) ^ 4 * Real.exp (-(lam ^ 2) * t) *
          Real.exp (-(-s - v) ^ 2 / (8 * t)) := by
  obtain ⟨CK, hCK0, hCK⟩ := exists_abs_apsK_le
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1 (by simp) 0)
  refine ⟨15 * B * CK, by positivity, fun t ht ht1 lam v s hu hv => ?_⟩
  rw [modeCommutator_D2_eq hψ lam v ht s]
  obtain ⟨k0, k1, k2, k3⟩ := hCK t ht ht1 lam (-s) v hu hv
  set L := |lam| + 1
  set w := 1 / t with hw
  set E := Real.exp (-(lam ^ 2) * t)
  set G := Real.exp (-(-s - v) ^ 2 / (8 * t))
  have hL : 1 ≤ L := by simp only [L]; linarith [abs_nonneg lam]
  have hw1 : 1 ≤ w := by rw [hw, le_div_iff₀ ht]; linarith
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have b1 := hB 1 (by simp) (-s)
  have b2 := hB 2 (by simp) (-s)
  have b3 := hB 3 (by simp) (-s)
  have b4 := hB 4 (by simp) (-s)
  set P := L ^ 4 * w ^ 4 * E * G with hP
  have hP0 : 0 ≤ P := by positivity
  -- each kernel term is ≤ CK P
  have hLw : ∀ i j : ℕ, i ≤ 4 → j ≤ 4 → L ^ i * w ^ j ≤ L ^ 4 * w ^ 4 := fun i j hi hj =>
    mul_le_mul (pow_le_pow_right₀ hL hi) (pow_le_pow_right₀ hw1 hj) (by positivity) (by positivity)
  have e0 : |apsHeatKernel lam t (-s) v| ≤ CK * P := by
    refine k0.trans ?_
    have := hLw 1 1 (by norm_num) (by norm_num)
    rw [pow_one, pow_one] at this
    calc CK * L * w * E * G = CK * (L * w) * E * G := by ring
      _ ≤ CK * (L ^ 4 * w ^ 4) * E * G := by gcongr
      _ = CK * P := by rw [hP]; ring
  have e1 : |apsK1 lam t (-s) v| ≤ CK * P := by
    refine k1.trans ?_
    calc CK * L ^ 2 * w ^ 2 * E * G = CK * (L ^ 2 * w ^ 2) * E * G := by ring
      _ ≤ CK * (L ^ 4 * w ^ 4) * E * G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLw 2 2 (by norm_num) (by norm_num)) hCK0) hE) hG
      _ = CK * P := by rw [hP]; ring
  have e2 : |apsK2 lam t (-s) v| ≤ CK * P := by
    refine k2.trans ?_
    calc CK * L ^ 3 * w ^ 3 * E * G = CK * (L ^ 3 * w ^ 3) * E * G := by ring
      _ ≤ CK * (L ^ 4 * w ^ 4) * E * G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLw 3 3 (by norm_num) (by norm_num)) hCK0) hE) hG
      _ = CK * P := by rw [hP]; ring
  have e3 : |apsK3 lam t (-s) v| ≤ CK * P := by
    refine k3.trans ?_
    rw [hP]; ring_nf; rfl
  -- the λ²-terms: λ² |K₀|, λ² |K₁| ≤ CK L² P / ... use L² ≤ L⁴, w ≤ ... directly
  have e0' : lam ^ 2 * |apsHeatKernel lam t (-s) v| ≤ CK * P := by
    refine (mul_le_mul_of_nonneg_left k0 (sq_nonneg lam)).trans ?_
    have hl2 : lam ^ 2 ≤ L ^ 2 := by
      have : |lam| ≤ L := by simp only [L]; linarith
      nlinarith [abs_nonneg lam, sq_abs lam]
    calc lam ^ 2 * (CK * L * w * E * G) ≤ L ^ 2 * (CK * L * w * E * G) := by gcongr
      _ = CK * (L ^ 3 * w) * E * G := by ring
      _ ≤ CK * (L ^ 4 * w ^ 4) * E * G := by
          have := hLw 3 1 (by norm_num) (by norm_num)
          rw [pow_one] at this
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (this) hCK0) hE) hG
      _ = CK * P := by rw [hP]; ring
  have e1' : lam ^ 2 * |apsK1 lam t (-s) v| ≤ CK * P := by
    refine (mul_le_mul_of_nonneg_left k1 (sq_nonneg lam)).trans ?_
    have hl2 : lam ^ 2 ≤ L ^ 2 := by
      have : |lam| ≤ L := by simp only [L]; linarith
      nlinarith [abs_nonneg lam, sq_abs lam]
    calc lam ^ 2 * (CK * L ^ 2 * w ^ 2 * E * G) ≤ L ^ 2 * (CK * L ^ 2 * w ^ 2 * E * G) := by gcongr
      _ = CK * (L ^ 4 * w ^ 2) * E * G := by ring
      _ ≤ CK * (L ^ 4 * w ^ 4) * E * G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLw 4 2 (by norm_num) (by norm_num)) hCK0) hE) hG
      _ = CK * P := by rw [hP]; ring
  have hCP : 0 ≤ CK * P := by positivity
  calc |-(deriv^[4] ψ (-s) * apsHeatKernel lam t (-s) v + 4 * deriv^[3] ψ (-s) * apsK1 lam t (-s) v +
        5 * deriv^[2] ψ (-s) * apsK2 lam t (-s) v + 2 * deriv^[1] ψ (-s) * apsK3 lam t (-s) v) +
      lam ^ 2 * (deriv^[2] ψ (-s) * apsHeatKernel lam t (-s) v +
        2 * deriv^[1] ψ (-s) * apsK1 lam t (-s) v)|
      ≤ |deriv^[4] ψ (-s)| * |apsHeatKernel lam t (-s) v| +
          4 * (|deriv^[3] ψ (-s)| * |apsK1 lam t (-s) v|) +
          5 * (|deriv^[2] ψ (-s)| * |apsK2 lam t (-s) v|) +
          2 * (|deriv^[1] ψ (-s)| * |apsK3 lam t (-s) v|) +
          (|deriv^[2] ψ (-s)| * (lam ^ 2 * |apsHeatKernel lam t (-s) v|) +
            2 * (|deriv^[1] ψ (-s)| * (lam ^ 2 * |apsK1 lam t (-s) v|))) := by
        have h1 := abs_add_le (-(deriv^[4] ψ (-s) * apsHeatKernel lam t (-s) v +
          4 * deriv^[3] ψ (-s) * apsK1 lam t (-s) v + 5 * deriv^[2] ψ (-s) * apsK2 lam t (-s) v +
          2 * deriv^[1] ψ (-s) * apsK3 lam t (-s) v)) (lam ^ 2 * (deriv^[2] ψ (-s) *
            apsHeatKernel lam t (-s) v + 2 * deriv^[1] ψ (-s) * apsK1 lam t (-s) v))
        refine h1.trans ?_
        rw [abs_neg]
        refine add_le_add ?_ ?_
        · refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;>
            simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
              abs_of_pos (by norm_num : (0:ℝ) < 5), abs_of_pos (by norm_num : (0:ℝ) < 2)] <;>
            ring_nf <;> rfl
        · rw [abs_mul, abs_of_nonneg (sq_nonneg lam)]
          refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg lam)).trans (le_of_eq ?_)
          simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          ring
    _ ≤ B * (CK * P) + 4 * (B * (CK * P)) + 5 * (B * (CK * P)) + 2 * (B * (CK * P)) +
          (B * (CK * P) + 2 * (B * (CK * P))) := by gcongr
    _ = 15 * B * CK * L ^ 4 * w ^ 4 * E * G := by rw [hP]; ring

end SpectralEta

end IndexTheory

import IndexTheory.Analysis.APSKernelHigherDerivBounds
import IndexTheory.Analysis.APSAdjointZeroMode
import IndexTheory.Geometry.CollarModeHeatAdj

/-! # Higher space derivatives of the adjoint APS kernel
The same nonzero modes as the reversed positive kernel, with the genuine Neumann
zero-mode correction retained through three derivatives.
-/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace IndexTheory.SpectralEta

/-- The second space derivative of the adjoint APS kernel. -/
def apsHeatKernelAdjD2 (lam t u v : ℝ) : ℝ :=
  apsK2 (-lam) t u v + if lam = 0 then 2 * freeHeatKernelD2 t (u + v) else 0

/-- The third space derivative of the adjoint APS kernel. -/
def apsHeatKernelAdjD3 (lam t u v : ℝ) : ℝ :=
  apsK3 (-lam) t u v + if lam = 0 then 2 * freeHeatKernelD3 t (u + v) else 0

private theorem adjDu_eq_reversed_add_image (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    apsHeatKernelAdjDu lam t u v = apsK1 (-lam) t u v +
      if lam = 0 then 2 * (-((u + v) / (2 * t)) * freeHeatKernel t (u + v)) else 0 := by
  by_cases hl : lam = 0
  · subst lam
    have hd := (hasDerivAt_apsHeatKernel_K1 0 ht u v).add
      (((hasDerivAt_freeHeatKernel ht (u + v)).comp_add_const u v).const_mul 2)
    have he : (fun w => apsHeatKernelAdj 0 t w v) =
        fun w => apsHeatKernel 0 t w v + 2 * freeHeatKernel t (w + v) := by
      funext w
      simpa using apsHeatKernelAdj_eq_neg_add_zeroMode 0 t w v
    change HasDerivAt (fun w => apsHeatKernel 0 t w v + 2 * freeHeatKernel t (w + v)) _ u at hd
    rw [← he] at hd
    simpa using (hasDerivAt_apsHeatKernelAdj 0 ht u v).unique hd
  · have he : (fun w => apsHeatKernelAdj lam t w v) =
        fun w => apsHeatKernel (-lam) t w v :=
      funext fun w => apsHeatKernelAdj_eq_neg_of_ne_zero hl t w v
    have hd := hasDerivAt_apsHeatKernel_K1 (-lam) ht u v
    rw [← he] at hd
    simpa [hl] using (hasDerivAt_apsHeatKernelAdj lam ht u v).unique hd

/-- Differentiating the existing first-derivative kernel gives the actual second derivative. -/
theorem hasDerivAt_apsHeatKernelAdjDu (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    HasDerivAt (fun w => apsHeatKernelAdjDu lam t w v) (apsHeatKernelAdjD2 lam t u v) u := by
  have he : (fun w => apsHeatKernelAdjDu lam t w v) = fun w => apsK1 (-lam) t w v +
      if lam = 0 then 2 * (-((w + v) / (2 * t)) * freeHeatKernel t (w + v)) else 0 :=
    funext fun w => adjDu_eq_reversed_add_image lam ht w v
  rw [he]
  unfold apsHeatKernelAdjD2
  by_cases hl : lam = 0
  · simp only [hl]
    exact (hasDerivAt_apsK1 (-0) ht u v).add
      (((hasDerivAt_freeHeatKernelD1 ht (u + v)).comp_add_const u v).const_mul 2)
  · simp only [ite_eq_right hl, add_zero]
    exact hasDerivAt_apsK1 (-lam) ht u v

/-- The third derivative retains the image correction at the zero mode. -/
theorem hasDerivAt_apsHeatKernelAdjD2 (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    HasDerivAt (fun w => apsHeatKernelAdjD2 lam t w v) (apsHeatKernelAdjD3 lam t u v) u := by
  unfold apsHeatKernelAdjD2 apsHeatKernelAdjD3
  by_cases hl : lam = 0
  · simp only [hl]
    exact (hasDerivAt_apsK2 (-0) ht u v).add
      (((hasDerivAt_freeHeatKernelD2 ht (u + v)).comp_add_const u v).const_mul 2)
  · simp only [ite_eq_right hl, add_zero]
    exact hasDerivAt_apsK2 (-lam) ht u v

private theorem abs_add_image_le {A F C CF L w E G G' : ℝ} {j : ℕ}
    (hCF : 0 ≤ CF) (hw : 0 ≤ w) (hGG : G' ≤ G)
    (hA : |A| ≤ C * L ^ j * w ^ j * E * G)
    (hF : |F| ≤ CF * w ^ j * G') (hL : L = 1) (hE : E = 1) :
    |A + 2 * F| ≤ (C + 2 * CF) * L ^ j * w ^ j * E * G := by
  subst L E
  simp only [one_pow, mul_one] at hA ⊢
  calc |A + 2 * F| ≤ |A| + 2 * |F| := by
        simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using abs_add_le A (2 * F)
    _ ≤ C * w ^ j * G + 2 * (CF * w ^ j * G) := by
        exact add_le_add hA (mul_le_mul_of_nonneg_left (hF.trans (by gcongr)) (by norm_num))
    _ = (C + 2 * CF) * w ^ j * G := by ring

/-- Uniform off-diagonal Gaussian bounds through the third derivative of the adjoint kernel. -/
theorem exists_abs_apsHeatKernelAdjD_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ lam u v : ℝ,
    0 ≤ u → 0 ≤ v →
    |apsHeatKernelAdj lam t u v| ≤ C * (|lam| + 1) * (1 / t) * Real.exp (-(lam ^ 2) * t) *
      Real.exp (-(u - v) ^ 2 / (8 * t)) ∧
    |apsHeatKernelAdjDu lam t u v| ≤ C * (|lam| + 1) ^ 2 * (1 / t) ^ 2 * Real.exp (-(lam ^ 2) * t) *
      Real.exp (-(u - v) ^ 2 / (8 * t)) ∧
    |apsHeatKernelAdjD2 lam t u v| ≤ C * (|lam| + 1) ^ 3 * (1 / t) ^ 3 * Real.exp (-(lam ^ 2) * t) *
      Real.exp (-(u - v) ^ 2 / (8 * t)) ∧
    |apsHeatKernelAdjD3 lam t u v| ≤ C * (|lam| + 1) ^ 4 * (1 / t) ^ 4 * Real.exp (-(lam ^ 2) * t) *
      Real.exp (-(u - v) ^ 2 / (8 * t)) := by
  obtain ⟨C, hC, hb⟩ := exists_abs_apsK_le
  obtain ⟨CF, hCF, hf⟩ := exists_abs_freeHeatKernelD_le
  refine ⟨C + 2 * CF, by positivity, fun t ht ht1 lam u v hu hv => ?_⟩
  obtain ⟨a0, a1, a2, a3⟩ := hb t ht ht1 (-lam) u v hu hv
  simp only [abs_neg, neg_sq] at a0 a1 a2 a3
  obtain ⟨f0, f1, f2, f3⟩ := hf t ht ht1 (u + v)
  have hGG : Real.exp (-(u + v) ^ 2 / (8 * t)) ≤ Real.exp (-(u - v) ^ 2 / (8 * t)) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg hu hv]
  rw [apsHeatKernelAdj_eq_neg_add_zeroMode, adjDu_eq_reversed_add_image lam ht]
  unfold apsHeatKernelAdjD2 apsHeatKernelAdjD3
  by_cases hl : lam = 0
  · subst lam
    simp only [ite_true]
    have hL : |(0 : ℝ)| + 1 = 1 := by norm_num
    have hE : Real.exp (-((0 : ℝ) ^ 2) * t) = 1 := by simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [pow_one] using
        (abs_add_image_le (j := 1) hCF (by positivity) hGG
          (by simpa only [pow_one] using a0) (by simpa only [pow_one] using f0) hL hE)
    · exact abs_add_image_le hCF (by positivity) hGG a1 f1 hL hE
    · exact abs_add_image_le hCF (by positivity) hGG a2 f2 hL hE
    · exact abs_add_image_le hCF (by positivity) hGG a3 f3 hL hE
  · simp only [ite_eq_right hl, add_zero]
    exact ⟨a0.trans (by gcongr; linarith), a1.trans (by gcongr; linarith),
      a2.trans (by gcongr; linarith), a3.trans (by gcongr; linarith)⟩

/-- **The `D²`-profile of the cut-off commutator, explicitly**: with `ψⱼ = ψ^{(j)}` and
`Kⱼ = ∂_u^j k_λ(t, ·, v)`, `-f″ + λ² f` for `f = adjCommutator ψ λ v t` equals
`-(ψ₄K₀ + 4ψ₃K₁ + 5ψ₂K₂ + 2ψ₁K₃)(-s) + λ² (ψ₂K₀ + 2ψ₁K₁)(-s)`. -/
theorem adjCommutator_D2_eq {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam v : ℝ) {t : ℝ} (ht : 0 < t)
    (s : ℝ) :
    -deriv (deriv (adjCommutator ψ lam v t)) s + lam ^ 2 * adjCommutator ψ lam v t s =
      -(deriv^[4] ψ (-s) * apsHeatKernelAdj lam t (-s) v + 4 * deriv^[3] ψ (-s) * apsHeatKernelAdjDu lam t (-s) v +
        5 * deriv^[2] ψ (-s) * apsHeatKernelAdjD2 lam t (-s) v + 2 * deriv^[1] ψ (-s) * apsHeatKernelAdjD3 lam t (-s) v) +
      lam ^ 2 * (deriv^[2] ψ (-s) * apsHeatKernelAdj lam t (-s) v +
        2 * deriv^[1] ψ (-s) * apsHeatKernelAdjDu lam t (-s) v) := by
  have hd : ∀ j : ℕ, ∀ x, HasDerivAt (deriv^[j] ψ) (deriv^[j + 1] ψ x) x := fun j x => by
    have := (((hψ.iterate_deriv j).differentiable (by simp)).differentiableAt (x := x)).hasDerivAt
    rwa [← Function.iterate_succ_apply' deriv j ψ] at this
  have hK0 : ∀ x, HasDerivAt (fun u => apsHeatKernelAdj lam t u v) (apsHeatKernelAdjDu lam t x v) x :=
    fun x => hasDerivAt_apsHeatKernelAdj lam ht x v
  have hK1 : ∀ x, HasDerivAt (fun u => apsHeatKernelAdjDu lam t u v) (apsHeatKernelAdjD2 lam t x v) x :=
    fun x => hasDerivAt_apsHeatKernelAdjDu lam ht x v
  have hK2 : ∀ x, HasDerivAt (fun u => apsHeatKernelAdjD2 lam t u v) (apsHeatKernelAdjD3 lam t x v) x :=
    fun x => hasDerivAt_apsHeatKernelAdjD2 lam ht x v
  -- f and its first derivative
  have hf : adjCommutator ψ lam v t = fun s =>
      deriv^[2] ψ (-s) * apsHeatKernelAdj lam t (-s) v + 2 * (deriv^[1] ψ (-s) * apsHeatKernelAdjDu lam t (-s) v) := by
    funext s
    unfold adjCommutator
    rw [show deriv (fun u => apsHeatKernelAdj lam t u v) = (fun u => apsHeatKernelAdjDu lam t u v) from funext fun u => (hasDerivAt_apsHeatKernelAdj lam ht u v).deriv]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    ring
  set f1 : ℝ → ℝ := fun s => -(deriv^[3] ψ (-s) * apsHeatKernelAdj lam t (-s) v +
      deriv^[2] ψ (-s) * apsHeatKernelAdjDu lam t (-s) v) +
    2 * -(deriv^[2] ψ (-s) * apsHeatKernelAdjDu lam t (-s) v + deriv^[1] ψ (-s) * apsHeatKernelAdjD2 lam t (-s) v)
  have hf1 : ∀ s, HasDerivAt (adjCommutator ψ lam v t) (f1 s) s := fun s => by
    rw [hf]
    exact (hasDerivAt_refl_mul (hd 2) hK0 s).add ((hasDerivAt_refl_mul (hd 1) hK1 s).const_mul 2)
  set f2 : ℝ → ℝ := fun s =>
    deriv^[4] ψ (-s) * apsHeatKernelAdj lam t (-s) v + 4 * deriv^[3] ψ (-s) * apsHeatKernelAdjDu lam t (-s) v +
      5 * deriv^[2] ψ (-s) * apsHeatKernelAdjD2 lam t (-s) v + 2 * deriv^[1] ψ (-s) * apsHeatKernelAdjD3 lam t (-s) v
  have hf2 : ∀ s, HasDerivAt f1 (f2 s) s := fun s => by
    have e1 := hasDerivAt_refl_mul (hd 3) hK0 s
    have e2 := hasDerivAt_refl_mul (hd 2) hK1 s
    have e3 := hasDerivAt_refl_mul (hd 2) hK1 s
    have e4 := hasDerivAt_refl_mul (hd 1) hK2 s
    have h := ((e1.add e2).neg).add (((e3.add e4).neg).const_mul 2)
    refine h.congr_deriv ?_
    simp only [f2]
    ring
  have hD1 : deriv (adjCommutator ψ lam v t) = f1 := funext fun s => (hf1 s).deriv
  have hD2 : deriv f1 = f2 := funext fun s => (hf2 s).deriv
  rw [hD1, hD2, hf]
  simp only [f2]
  ring


/-- **Gaussian bound for the `D²`-profile of the cut-off commutator**: for a smooth cut-off with
bounded derivatives, `u = -s ≥ 0`, `v ≥ 0`, `0 < t ≤ 1`,
`|-f″ + λ² f| ≤ C (|λ| + 1)^4 (1/t)^4 e^{-λ²t} e^{-(u-v)²/8t}`, and the profile vanishes where
`ψ′, …, ψ⁗` vanish. -/
theorem exists_abs_adjCommutator_D2_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {B : ℝ}
    (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ lam v s : ℝ, 0 ≤ -s → 0 ≤ v →
      |-deriv (deriv (adjCommutator ψ lam v t)) s + lam ^ 2 * adjCommutator ψ lam v t s| ≤
        C * (|lam| + 1) ^ 4 * (1 / t) ^ 4 * Real.exp (-(lam ^ 2) * t) *
          Real.exp (-(-s - v) ^ 2 / (8 * t)) := by
  obtain ⟨CK, hCK0, hCK⟩ := exists_abs_apsHeatKernelAdjD_le
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1 (by simp) 0)
  refine ⟨15 * B * CK, by positivity, fun t ht ht1 lam v s hu hv => ?_⟩
  rw [adjCommutator_D2_eq hψ lam v ht s]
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
  have e0 : |apsHeatKernelAdj lam t (-s) v| ≤ CK * P := by
    refine k0.trans ?_
    have := hLw 1 1 (by norm_num) (by norm_num)
    rw [pow_one, pow_one] at this
    calc CK * L * w * E * G = CK * (L * w) * E * G := by ring
      _ ≤ CK * (L ^ 4 * w ^ 4) * E * G := by gcongr
      _ = CK * P := by rw [hP]; ring
  have e1 : |apsHeatKernelAdjDu lam t (-s) v| ≤ CK * P := by
    refine k1.trans ?_
    calc CK * L ^ 2 * w ^ 2 * E * G = CK * (L ^ 2 * w ^ 2) * E * G := by ring
      _ ≤ CK * (L ^ 4 * w ^ 4) * E * G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLw 2 2 (by norm_num) (by norm_num)) hCK0) hE) hG
      _ = CK * P := by rw [hP]; ring
  have e2 : |apsHeatKernelAdjD2 lam t (-s) v| ≤ CK * P := by
    refine k2.trans ?_
    calc CK * L ^ 3 * w ^ 3 * E * G = CK * (L ^ 3 * w ^ 3) * E * G := by ring
      _ ≤ CK * (L ^ 4 * w ^ 4) * E * G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLw 3 3 (by norm_num) (by norm_num)) hCK0) hE) hG
      _ = CK * P := by rw [hP]; ring
  have e3 : |apsHeatKernelAdjD3 lam t (-s) v| ≤ CK * P := by
    refine k3.trans ?_
    rw [hP]; ring_nf; rfl
  -- the λ²-terms: λ² |K₀|, λ² |K₁| ≤ CK L² P / ... use L² ≤ L⁴, w ≤ ... directly
  have e0' : lam ^ 2 * |apsHeatKernelAdj lam t (-s) v| ≤ CK * P := by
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
  have e1' : lam ^ 2 * |apsHeatKernelAdjDu lam t (-s) v| ≤ CK * P := by
    refine (mul_le_mul_of_nonneg_left k1 (sq_nonneg lam)).trans ?_
    have hl2 : lam ^ 2 ≤ L ^ 2 := by
      have : |lam| ≤ L := by simp only [L]; linarith
      nlinarith [abs_nonneg lam, sq_abs lam]
    calc lam ^ 2 * (CK * L ^ 2 * w ^ 2 * E * G) ≤ L ^ 2 * (CK * L ^ 2 * w ^ 2 * E * G) := by gcongr
      _ = CK * (L ^ 4 * w ^ 2) * E * G := by ring
      _ ≤ CK * (L ^ 4 * w ^ 4) * E * G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLw 4 2 (by norm_num) (by norm_num)) hCK0) hE) hG
      _ = CK * P := by rw [hP]; ring
  have hCP : 0 ≤ CK * P := by positivity
  calc |-(deriv^[4] ψ (-s) * apsHeatKernelAdj lam t (-s) v + 4 * deriv^[3] ψ (-s) * apsHeatKernelAdjDu lam t (-s) v +
        5 * deriv^[2] ψ (-s) * apsHeatKernelAdjD2 lam t (-s) v + 2 * deriv^[1] ψ (-s) * apsHeatKernelAdjD3 lam t (-s) v) +
      lam ^ 2 * (deriv^[2] ψ (-s) * apsHeatKernelAdj lam t (-s) v +
        2 * deriv^[1] ψ (-s) * apsHeatKernelAdjDu lam t (-s) v)|
      ≤ |deriv^[4] ψ (-s)| * |apsHeatKernelAdj lam t (-s) v| +
          4 * (|deriv^[3] ψ (-s)| * |apsHeatKernelAdjDu lam t (-s) v|) +
          5 * (|deriv^[2] ψ (-s)| * |apsHeatKernelAdjD2 lam t (-s) v|) +
          2 * (|deriv^[1] ψ (-s)| * |apsHeatKernelAdjD3 lam t (-s) v|) +
          (|deriv^[2] ψ (-s)| * (lam ^ 2 * |apsHeatKernelAdj lam t (-s) v|) +
            2 * (|deriv^[1] ψ (-s)| * (lam ^ 2 * |apsHeatKernelAdjDu lam t (-s) v|))) := by
        have h1 := abs_add_le (-(deriv^[4] ψ (-s) * apsHeatKernelAdj lam t (-s) v +
          4 * deriv^[3] ψ (-s) * apsHeatKernelAdjDu lam t (-s) v + 5 * deriv^[2] ψ (-s) * apsHeatKernelAdjD2 lam t (-s) v +
          2 * deriv^[1] ψ (-s) * apsHeatKernelAdjD3 lam t (-s) v)) (lam ^ 2 * (deriv^[2] ψ (-s) *
            apsHeatKernelAdj lam t (-s) v + 2 * deriv^[1] ψ (-s) * apsHeatKernelAdjDu lam t (-s) v))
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


end IndexTheory.SpectralEta

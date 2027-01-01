import IndexTheory.Analysis.APSHalfLineGaussianBounds

/-!
# Derivative bounds for the half-line APS heat kernels

Gaussian bounds for the `u`-derivatives of the Dirichlet, Robin and APS half-line heat kernels of
each eigenvalue, uniform in the eigenvalue up to explicit polynomial factors.
-/
noncomputable section
open Set Filter Topology

namespace IndexTheory

/-! ### Normal derivatives of the one-dimensional APS heat kernels

Explicit `u`-derivatives of the Dirichlet/Robin (hence APS) mode kernels and Gaussian bounds
`|∂_u k_λ(t,u,v)| ≤ (2/(√t √(4πt)) + 2λ² + |λ|/√(πt)) e^{-λ²t} e^{-(u-v)²/8t}` for `u, v ≥ 0`:
the input for the cut-off commutator `[∂_u², φ(u)]` of the cylinder piece of the APS parametrix. -/

namespace SpectralEta

/-- `∂ₓ` of the free heat kernel: `-(x/2t) F_t(x)`. -/
theorem hasDerivAt_freeHeatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => freeHeatKernel t y) (-(x / (2 * t)) * freeHeatKernel t x) x := by
  unfold freeHeatKernel
  have h := (((hasDerivAt_pow 2 x).neg).div_const (4 * t)).exp.div_const
    (Real.sqrt (4 * Real.pi * t))
  convert h using 1
  norm_num
  field_simp
  ring

private theorem c6_y_le (y : ℝ) : y ≤ 2 * Real.exp (y ^ 2 / 8) := by
  have h := Real.add_one_le_exp (y ^ 2 / 8)
  nlinarith [sq_nonneg (y / 2 - 1)]

/-- `(|x|/2t) F_t(x) ≤ e^{-x²/8t} / (√t √(4πt))`. -/
theorem abs_div_mul_freeHeatKernel_le {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |x| / (2 * t) * freeHeatKernel t x ≤
      Real.exp (-x ^ 2 / (8 * t)) / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hpi : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  have hy := c6_y_le (|x| / Real.sqrt t)
  have hy2 : (|x| / Real.sqrt t) ^ 2 / 8 = x ^ 2 / (8 * t) := by
    rw [div_pow, sq_abs, hsq]; ring
  rw [hy2] at hy
  have hx : |x| ≤ 2 * Real.sqrt t * Real.exp (x ^ 2 / (8 * t)) := by
    rw [div_le_iff₀ hq] at hy; linarith
  have hexp : Real.exp (x ^ 2 / (8 * t)) * Real.exp (-x ^ 2 / (4 * t)) =
      Real.exp (-x ^ 2 / (8 * t)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  unfold freeHeatKernel
  calc |x| / (2 * t) * (Real.exp (-x ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t))
      = |x| * Real.exp (-x ^ 2 / (4 * t)) / (2 * t * Real.sqrt (4 * Real.pi * t)) := by
        field_simp
    _ ≤ (2 * Real.sqrt t * Real.exp (x ^ 2 / (8 * t))) * Real.exp (-x ^ 2 / (4 * t)) /
          (2 * t * Real.sqrt (4 * Real.pi * t)) := by
        gcongr
    _ = Real.exp (-x ^ 2 / (8 * t)) / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) := by
        rw [mul_assoc, hexp, div_eq_div_iff (by positivity) (by positivity)]
        linear_combination (2 * Real.sqrt (4 * Real.pi * t) * Real.exp (-x ^ 2 / (8 * t))) *
          (Real.mul_self_sqrt ht.le)

private theorem c6_gauss_le {t u v : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.exp (-(u + v) ^ 2 / (8 * t)) ≤ Real.exp (-(u - v) ^ 2 / (8 * t)) := by
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right (by linarith)]
  nlinarith [mul_nonneg hu hv]

private theorem c6_gauss48 {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Real.exp (-x ^ 2 / (4 * t)) ≤ Real.exp (-x ^ 2 / (8 * t)) := by
  rw [Real.exp_le_exp]
  have : x ^ 2 / (8 * t) ≤ x ^ 2 / (4 * t) :=
    div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
  rw [neg_div, neg_div]; linarith

/-- The `u`-derivative of the Dirichlet mode kernel. -/
def dirichletHeatKernelDu (lam t u v : ℝ) : ℝ :=
  Real.exp (-(lam ^ 2) * t) * (-((u - v) / (2 * t)) * freeHeatKernel t (u - v) +
    (u + v) / (2 * t) * freeHeatKernel t (u + v))

theorem hasDerivAt_dirichletHeatKernel (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    HasDerivAt (fun w => dirichletHeatKernel lam t w v) (dirichletHeatKernelDu lam t u v) u := by
  have h1 : HasDerivAt (fun w => freeHeatKernel t (w - v))
      (-((u - v) / (2 * t)) * freeHeatKernel t (u - v)) u :=
    (hasDerivAt_freeHeatKernel ht (u - v)).comp_sub_const u v
  have h2 : HasDerivAt (fun w => freeHeatKernel t (w + v))
      (-((u + v) / (2 * t)) * freeHeatKernel t (u + v)) u :=
    (hasDerivAt_freeHeatKernel ht (u + v)).comp_add_const u v
  have h := (h1.sub h2).const_mul (Real.exp (-(lam ^ 2) * t))
  have hf : (fun w => dirichletHeatKernel lam t w v) =
      fun w => Real.exp (-(lam ^ 2) * t) * (freeHeatKernel t (w - v) - freeHeatKernel t (w + v)) :=
    rfl
  rw [hf]
  refine h.congr_deriv ?_
  unfold dirichletHeatKernelDu
  ring

theorem abs_dirichletHeatKernelDu_le (lam : ℝ) {t u v : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    (hv : 0 ≤ v) :
    |dirichletHeatKernelDu lam t u v| ≤
      2 / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) * Real.exp (-(lam ^ 2) * t) *
        Real.exp (-(u - v) ^ 2 / (8 * t)) := by
  have h1 := abs_div_mul_freeHeatKernel_le ht (u - v)
  have h2 := abs_div_mul_freeHeatKernel_le ht (u + v)
  have hg := c6_gauss_le ht hu hv
  have hd : 0 < Real.sqrt t * Real.sqrt (4 * Real.pi * t) := by positivity
  have hF1n : 0 ≤ freeHeatKernel t (u - v) := by unfold freeHeatKernel; positivity
  have hF2n : 0 ≤ freeHeatKernel t (u + v) := by unfold freeHeatKernel; positivity
  have ha1 : |-((u - v) / (2 * t)) * freeHeatKernel t (u - v)| =
      |u - v| / (2 * t) * freeHeatKernel t (u - v) := by
    rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * t), abs_of_nonneg hF1n]
  have ha2 : |(u + v) / (2 * t) * freeHeatKernel t (u + v)| =
      |u + v| / (2 * t) * freeHeatKernel t (u + v) := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * t), abs_of_nonneg hF2n]
  unfold dirichletHeatKernelDu
  rw [abs_mul, Real.abs_exp]
  have hsum : |-((u - v) / (2 * t)) * freeHeatKernel t (u - v) +
      (u + v) / (2 * t) * freeHeatKernel t (u + v)| ≤
      2 * (Real.exp (-(u - v) ^ 2 / (8 * t)) / (Real.sqrt t * Real.sqrt (4 * Real.pi * t))) := by
    refine (abs_add_le _ _).trans ?_
    rw [ha1, ha2]
    have : Real.exp (-(u + v) ^ 2 / (8 * t)) / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) ≤
        Real.exp (-(u - v) ^ 2 / (8 * t)) / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) :=
      div_le_div_of_nonneg_right hg hd.le
    linarith
  calc Real.exp (-(lam ^ 2) * t) * |-((u - v) / (2 * t)) * freeHeatKernel t (u - v) +
        (u + v) / (2 * t) * freeHeatKernel t (u + v)|
      ≤ Real.exp (-(lam ^ 2) * t) *
          (2 * (Real.exp (-(u - v) ^ 2 / (8 * t)) / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)))) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = _ := by ring

private theorem c6_exp_id (lam : ℝ) {t : ℝ} (ht : 0 < t) (w : ℝ) :
    Real.exp (|lam| * w) * Real.exp (-(w / (2 * Real.sqrt t) + |lam| * Real.sqrt t) ^ 2) =
      Real.exp (-(lam ^ 2) * t) * Real.exp (-w ^ 2 / (4 * t)) := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hl : |lam| ^ 2 = lam ^ 2 := sq_abs lam
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  rw [hsq]
  linear_combination (-16 * t ^ 3) * hl

/-- The `u`-derivative of the Robin mode kernel. -/
def robinHeatKernelDu (lam t u v : ℝ) : ℝ :=
  Real.exp (-(lam ^ 2) * t) * (-((u - v) / (2 * t)) * freeHeatKernel t (u - v) -
    (u + v) / (2 * t) * freeHeatKernel t (u + v)) -
  (|lam| * (Real.exp (|lam| * (u + v)) * |lam|) *
      erfc ((u + v) / (2 * Real.sqrt t) + |lam| * Real.sqrt t) +
    |lam| * Real.exp (|lam| * (u + v)) *
      (-(2 / Real.sqrt Real.pi) *
        Real.exp (-((u + v) / (2 * Real.sqrt t) + |lam| * Real.sqrt t) ^ 2) *
        (1 / (2 * Real.sqrt t))))

theorem hasDerivAt_robinHeatKernel (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    HasDerivAt (fun w => robinHeatKernel lam t w v) (robinHeatKernelDu lam t u v) u := by
  have h1 : HasDerivAt (fun w => freeHeatKernel t (w - v))
      (-((u - v) / (2 * t)) * freeHeatKernel t (u - v)) u :=
    (hasDerivAt_freeHeatKernel ht (u - v)).comp_sub_const u v
  have h2 : HasDerivAt (fun w => freeHeatKernel t (w + v))
      (-((u + v) / (2 * t)) * freeHeatKernel t (u + v)) u :=
    (hasDerivAt_freeHeatKernel ht (u + v)).comp_add_const u v
  have hA := (h1.add h2).const_mul (Real.exp (-(lam ^ 2) * t))
  have he : HasDerivAt (fun w => Real.exp (|lam| * (w + v)))
      (Real.exp (|lam| * (u + v)) * |lam|) u := by
    have := (((hasDerivAt_id u).add_const v).const_mul |lam|).exp
    simpa using this
  have ha : HasDerivAt (fun w => (w + v) / (2 * Real.sqrt t) + |lam| * Real.sqrt t)
      (1 / (2 * Real.sqrt t)) u := by
    have := (((hasDerivAt_id u).add_const v).div_const (2 * Real.sqrt t)).add_const
      (|lam| * Real.sqrt t)
    simpa using this
  have herf := (hasDerivAt_erfc ((u + v) / (2 * Real.sqrt t) + |lam| * Real.sqrt t)).comp u ha
  have hC := (he.const_mul |lam|).mul herf
  have h := hA.sub hC
  have hf : (fun w => robinHeatKernel lam t w v) = fun w =>
      Real.exp (-(lam ^ 2) * t) * (freeHeatKernel t (w - v) + freeHeatKernel t (w + v)) -
        |lam| * Real.exp (|lam| * (w + v)) *
          (erfc ∘ fun w => (w + v) / (2 * Real.sqrt t) + |lam| * Real.sqrt t) w := rfl
  rw [hf]
  refine h.congr_deriv ?_
  unfold robinHeatKernelDu
  simp only [Function.comp_def]
  ring

theorem abs_robinHeatKernelDu_le (lam : ℝ) {t u v : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |robinHeatKernelDu lam t u v| ≤
      (2 / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) + 2 * lam ^ 2 +
          |lam| / (Real.sqrt Real.pi * Real.sqrt t)) * Real.exp (-(lam ^ 2) * t) *
        Real.exp (-(u - v) ^ 2 / (8 * t)) := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  set a := (u + v) / (2 * Real.sqrt t) + |lam| * Real.sqrt t with ha
  have harg : 0 ≤ a := by positivity
  have hid := c6_exp_id lam ht (u + v)
  rw [← ha] at hid
  have hE := erfc_le a harg
  have hE0 := erfc_nonneg a
  set G := Real.exp (-(u - v) ^ 2 / (8 * t)) with hG
  have hg1 : Real.exp (-(u + v) ^ 2 / (4 * t)) ≤ G :=
    (c6_gauss48 ht (u + v)).trans (c6_gauss_le ht hu hv)
  have hel := (Real.exp_pos (-(lam ^ 2) * t)).le
  have hA : |Real.exp (-(lam ^ 2) * t) * (-((u - v) / (2 * t)) * freeHeatKernel t (u - v) -
      (u + v) / (2 * t) * freeHeatKernel t (u + v))| ≤
      2 / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) * Real.exp (-(lam ^ 2) * t) * G := by
    have hd := abs_dirichletHeatKernelDu_le lam ht hu hv
    unfold dirichletHeatKernelDu at hd
    have hF2n : 0 ≤ freeHeatKernel t (u + v) := by unfold freeHeatKernel; positivity
    have hF1n : 0 ≤ freeHeatKernel t (u - v) := by unfold freeHeatKernel; positivity
    have h1 := abs_div_mul_freeHeatKernel_le ht (u - v)
    have h2 := abs_div_mul_freeHeatKernel_le ht (u + v)
    have hd' : 0 < Real.sqrt t * Real.sqrt (4 * Real.pi * t) := by positivity
    have hgg : Real.exp (-(u + v) ^ 2 / (8 * t)) ≤ G := c6_gauss_le ht hu hv
    rw [abs_mul, Real.abs_exp]
    have : Real.exp (-(u + v) ^ 2 / (8 * t)) / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) ≤
        G / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) := div_le_div_of_nonneg_right hgg hd'.le
    have hin : |-((u - v) / (2 * t)) * freeHeatKernel t (u - v) -
        (u + v) / (2 * t) * freeHeatKernel t (u + v)| ≤
        2 / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) * G := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * t),
        abs_of_nonneg hF1n, abs_of_nonneg hF2n]
      calc |u - v| / (2 * t) * freeHeatKernel t (u - v) +
            |u + v| / (2 * t) * freeHeatKernel t (u + v)
          ≤ G / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) +
              G / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) := add_le_add h1 (h2.trans this)
        _ = 2 / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) * G := by ring
    calc Real.exp (-(lam ^ 2) * t) * |-((u - v) / (2 * t)) * freeHeatKernel t (u - v) -
          (u + v) / (2 * t) * freeHeatKernel t (u + v)|
        ≤ Real.exp (-(lam ^ 2) * t) * (2 / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) * G) :=
          mul_le_mul_of_nonneg_left hin hel
      _ = _ := by ring
  have hB : |lam| * (Real.exp (|lam| * (u + v)) * |lam|) * erfc a ≤
      2 * lam ^ 2 * Real.exp (-(lam ^ 2) * t) * G := by
    calc |lam| * (Real.exp (|lam| * (u + v)) * |lam|) * erfc a
        ≤ |lam| * (Real.exp (|lam| * (u + v)) * |lam|) * (2 * Real.exp (-a ^ 2)) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = 2 * |lam| ^ 2 * (Real.exp (|lam| * (u + v)) * Real.exp (-a ^ 2)) := by ring
      _ = 2 * lam ^ 2 * Real.exp (-(lam ^ 2) * t) * Real.exp (-(u + v) ^ 2 / (4 * t)) := by
          rw [hid, sq_abs]; ring
      _ ≤ 2 * lam ^ 2 * Real.exp (-(lam ^ 2) * t) * G :=
          mul_le_mul_of_nonneg_left hg1 (by positivity)
  have hC : |(|lam| * Real.exp (|lam| * (u + v)) *
      (-(2 / Real.sqrt Real.pi) * Real.exp (-a ^ 2) * (1 / (2 * Real.sqrt t))))| ≤
      |lam| / (Real.sqrt Real.pi * Real.sqrt t) * Real.exp (-(lam ^ 2) * t) * G := by
    have : |(|lam| * Real.exp (|lam| * (u + v)) *
        (-(2 / Real.sqrt Real.pi) * Real.exp (-a ^ 2) * (1 / (2 * Real.sqrt t))))| =
        |lam| / (Real.sqrt Real.pi * Real.sqrt t) *
          (Real.exp (|lam| * (u + v)) * Real.exp (-a ^ 2)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_abs, Real.abs_exp, Real.abs_exp,
        abs_of_pos (by positivity : (0:ℝ) < 2 / Real.sqrt Real.pi),
        abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.sqrt t))]
      field_simp
    rw [this, hid]
    have hc : 0 ≤ |lam| / (Real.sqrt Real.pi * Real.sqrt t) := by positivity
    calc |lam| / (Real.sqrt Real.pi * Real.sqrt t) *
          (Real.exp (-(lam ^ 2) * t) * Real.exp (-(u + v) ^ 2 / (4 * t)))
        ≤ |lam| / (Real.sqrt Real.pi * Real.sqrt t) * (Real.exp (-(lam ^ 2) * t) * G) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg1 hel) hc
      _ = _ := by ring
  have hB' : |(|lam| * (Real.exp (|lam| * (u + v)) * |lam|) * erfc a)| ≤
      2 * lam ^ 2 * Real.exp (-(lam ^ 2) * t) * G := by
    rw [abs_of_nonneg (by positivity)]; exact hB
  unfold robinHeatKernelDu
  rw [← ha]
  refine (abs_sub _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans
    ((add_le_add hA (add_le_add hB' hC)).trans (le_of_eq ?_)))
  ring

/-- `∂_u` of the `D*D` mode kernel. -/
def apsHeatKernelDu (lam t u v : ℝ) : ℝ :=
  if 0 ≤ lam then dirichletHeatKernelDu lam t u v else robinHeatKernelDu lam t u v

/-- `∂_u` of the `DD*` mode kernel. -/
def apsHeatKernelAdjDu (lam t u v : ℝ) : ℝ :=
  if 0 ≤ lam then robinHeatKernelDu lam t u v else dirichletHeatKernelDu lam t u v

theorem hasDerivAt_apsHeatKernel (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    HasDerivAt (fun w => apsHeatKernel lam t w v) (apsHeatKernelDu lam t u v) u := by
  unfold apsHeatKernel apsHeatKernelDu
  split_ifs
  · exact hasDerivAt_dirichletHeatKernel lam ht u v
  · exact hasDerivAt_robinHeatKernel lam ht u v

theorem hasDerivAt_apsHeatKernelAdj (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    HasDerivAt (fun w => apsHeatKernelAdj lam t w v) (apsHeatKernelAdjDu lam t u v) u := by
  unfold apsHeatKernelAdj apsHeatKernelAdjDu
  split_ifs
  · exact hasDerivAt_robinHeatKernel lam ht u v
  · exact hasDerivAt_dirichletHeatKernel lam ht u v

private theorem c6_dir_le_robin (lam : ℝ) {t u v : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |dirichletHeatKernelDu lam t u v| ≤
      (2 / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) + 2 * lam ^ 2 +
          |lam| / (Real.sqrt Real.pi * Real.sqrt t)) * Real.exp (-(lam ^ 2) * t) *
        Real.exp (-(u - v) ^ 2 / (8 * t)) := by
  refine (abs_dirichletHeatKernelDu_le lam ht hu hv).trans ?_
  have : 0 ≤ 2 * lam ^ 2 + |lam| / (Real.sqrt Real.pi * Real.sqrt t) := by positivity
  have hE : 0 ≤ Real.exp (-(lam ^ 2) * t) * Real.exp (-(u - v) ^ 2 / (8 * t)) := by positivity
  nlinarith

/-- **Gaussian bound for `∂_u` of the APS mode kernels** (`u, v ≥ 0`). -/
theorem abs_apsHeatKernelDu_le (lam : ℝ) {t u v : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |apsHeatKernelDu lam t u v| ≤
      (2 / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) + 2 * lam ^ 2 +
          |lam| / (Real.sqrt Real.pi * Real.sqrt t)) * Real.exp (-(lam ^ 2) * t) *
        Real.exp (-(u - v) ^ 2 / (8 * t)) := by
  unfold apsHeatKernelDu
  split_ifs
  · exact c6_dir_le_robin lam ht hu hv
  · exact abs_robinHeatKernelDu_le lam ht hu hv

theorem abs_apsHeatKernelAdjDu_le (lam : ℝ) {t u v : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |apsHeatKernelAdjDu lam t u v| ≤
      (2 / (Real.sqrt t * Real.sqrt (4 * Real.pi * t)) + 2 * lam ^ 2 +
          |lam| / (Real.sqrt Real.pi * Real.sqrt t)) * Real.exp (-(lam ^ 2) * t) *
        Real.exp (-(u - v) ^ 2 / (8 * t)) := by
  unfold apsHeatKernelAdjDu
  split_ifs
  · exact abs_robinHeatKernelDu_le lam ht hu hv
  · exact c6_dir_le_robin lam ht hu hv

end SpectralEta

end IndexTheory

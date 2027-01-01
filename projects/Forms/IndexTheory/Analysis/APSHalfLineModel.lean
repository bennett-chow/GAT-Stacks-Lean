import IndexTheory.Analysis.SpectralEta

/-!
# APS cylinder heat kernels and the eta boundary term

One-dimensional spectral core of the Atiyah–Patodi–Singer boundary analysis (APS I §2–3),
stated per eigenvalue `λ` of the tangential operator and then summed over a real spectrum
`lam : ι → ℝ` with the hypotheses of `IndexTheory.Analysis.SpectralEta`.

Proved here:
* the complementary error function `erfc` (defined by the Gaussian tail integral) and its basic
  calculus, and `sign λ · erfc(|λ|√t) = π^{-1/2} ∫_t^∞ s^{-1/2} λ e^{-λ²s} ds`;
* for each mode `D = ∂_u + λ` on `[0, ∞)`, the explicit heat kernels of `D*D` and `DD*` with
  the APS condition (projection onto `λ ≥ 0`; Dirichlet/Robin/Neumann), proofs that they solve
  `∂_t K = ∂_u² K - λ² K` and the boundary conditions, and the trace identity
  `∫₀^∞ (K_{D*D} - K_{DD*})(t,u,u) du = -sign₊(λ) erfc(|λ|√t)/2` with `sign₊ 0 = +1`;
* summed over a gap spectrum with polynomial growth: the series of diagonal differences is
  integrable, summation and `u`-integration commute, and as `t → 0⁺` the integrated summed
  difference tends to `-(η(0) + h)/2 = -reducedSpectralEtaZero`;
* B05 on coefficients: `∑ aᵢ e^{-uλᵢ}` is square integrable on `(0, ∞)` iff `aᵢ = 0` whenever
  `λᵢ ≤ 0`.

Not proved here: the operator `σ(∂_u + A)` on the half-cylinder `Y × [0, ∞)` and its
separation of variables into these modes, the identification of these kernels with its heat
kernel, the spectral-projection boundary problem on a manifold, and Fredholmness.
-/
open Set Filter Topology Asymptotics MeasureTheory

namespace IndexTheory.SpectralEta

/-! ### The complementary error function -/

/-- The complementary error function `erfc x = (2/√π) ∫_x^∞ e^{-s²} ds`. -/
noncomputable def erfc (x : ℝ) : ℝ :=
  2 / Real.sqrt Real.pi * ∫ s in Ioi x, Real.exp (-s ^ 2)

private theorem gauss_eq (s : ℝ) : Real.exp (-s ^ 2) = Real.exp (-1 * s ^ 2) := by ring_nf

private theorem integrable_gauss : Integrable fun s : ℝ => Real.exp (-s ^ 2) := by
  simpa [gauss_eq] using integrable_exp_neg_mul_sq one_pos

private theorem continuous_gauss : Continuous fun s : ℝ => Real.exp (-s ^ 2) := by fun_prop

private theorem integral_gauss_Ioi_zero :
    ∫ s in Ioi (0 : ℝ), Real.exp (-s ^ 2) = Real.sqrt Real.pi / 2 := by
  simpa [gauss_eq] using integral_gaussian_Ioi 1

private theorem integral_gauss_Ioi (x : ℝ) :
    ∫ s in Ioi x, Real.exp (-s ^ 2) =
      Real.sqrt Real.pi / 2 - ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2) := by
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := x) integrable_gauss.integrableOn
    integrable_gauss.integrableOn
  have h2 := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) integrable_gauss.integrableOn
    integrable_gauss.integrableOn
  have h3 := intervalIntegral.integral_Iic_sub_Iic (a := (0 : ℝ)) (b := x)
    integrable_gauss.integrableOn integrable_gauss.integrableOn
  rw [integral_gauss_Ioi_zero] at h2
  linarith

/-- `erfc x = 1 - (2/√π) ∫_0^x e^{-s²} ds`. -/
theorem erfc_eq (x : ℝ) :
    erfc x = 1 - 2 / Real.sqrt Real.pi * ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2) := by
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [erfc, integral_gauss_Ioi]
  field_simp

@[simp] theorem erfc_zero : erfc 0 = 1 := by simp [erfc_eq]

theorem hasDerivAt_erfc (x : ℝ) :
    HasDerivAt erfc (-(2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2)) x := by
  have h := (continuous_gauss.integral_hasStrictDerivAt 0 x).hasDerivAt
  have h2 := (h.const_mul (2 / Real.sqrt Real.pi)).const_sub 1
  convert h2 using 1
  · funext y; exact erfc_eq y
  · ring

theorem continuous_erfc : Continuous erfc :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_erfc x).continuousAt

theorem erfc_nonneg (x : ℝ) : 0 ≤ erfc x :=
  mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun s _ => (Real.exp_pos _).le)

/-- Gaussian tail bound `erfc x ≤ 2 e^{-x²}` for `x ≥ 0`. -/
theorem erfc_le (x : ℝ) (hx : 0 ≤ x) : erfc x ≤ 2 * Real.exp (-x ^ 2) := by
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hint : Integrable fun s : ℝ => Real.exp (-x ^ 2) * Real.exp (-(s - x) ^ 2) :=
    (integrable_gauss.comp_sub_right x).const_mul _
  have h1 : ∫ s in Ioi x, Real.exp (-s ^ 2) ≤
      ∫ s in Ioi x, Real.exp (-x ^ 2) * Real.exp (-(s - x) ^ 2) := by
    refine setIntegral_mono_on integrable_gauss.integrableOn hint.integrableOn measurableSet_Ioi
      (fun s hs => ?_)
    have hs' : x < s := hs
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h2 : ∫ s in Ioi x, Real.exp (-x ^ 2) * Real.exp (-(s - x) ^ 2) ≤
      ∫ s, Real.exp (-x ^ 2) * Real.exp (-(s - x) ^ 2) :=
    setIntegral_le_integral hint (Eventually.of_forall fun s => by positivity)
  have h3 : ∫ s, Real.exp (-x ^ 2) * Real.exp (-(s - x) ^ 2) =
      Real.exp (-x ^ 2) * Real.sqrt Real.pi := by
    rw [integral_const_mul, integral_sub_right_eq_self (fun s => Real.exp (-s ^ 2)) x]
    congr 1
    simpa [gauss_eq] using integral_gaussian 1
  rw [erfc]
  calc 2 / Real.sqrt Real.pi * ∫ s in Ioi x, Real.exp (-s ^ 2)
      ≤ 2 / Real.sqrt Real.pi * (Real.exp (-x ^ 2) * Real.sqrt Real.pi) :=
        mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3.le)) (by positivity)
    _ = 2 * Real.exp (-x ^ 2) := by field_simp

theorem tendsto_erfc_atTop : Tendsto erfc atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => 2 * Real.exp (-x ^ 2)) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => -x ^ 2) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall erfc_nonneg) ?_
  filter_upwards [eventually_ge_atTop 0] with x hx using erfc_le x hx

/-! ### One eigenvalue: `sign λ · erfc(|λ|√t)` as a heat-trace tail integral -/

private theorem hasDerivAt_erfc_sqrt (μ : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r => erfc (μ * Real.sqrt r))
      (-(1 / Real.sqrt Real.pi) * s ^ (-(1 / 2 : ℝ)) * μ * Real.exp (-(μ ^ 2) * s)) s := by
  have h1 := (Real.hasDerivAt_sqrt hs.ne').const_mul μ
  have h2 := (hasDerivAt_erfc (μ * Real.sqrt s)).comp s h1
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hr : s ^ (-(1 / 2 : ℝ)) = (Real.sqrt s)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.le]
  convert h2 using 1
  · rfl
  · rw [hr, mul_pow, Real.sq_sqrt hs.le]
    field_simp

/-- The heat-trace tail integrand of one eigenvalue is integrable on `(t, ∞)`. -/
theorem integrableOn_rpow_mul_heat_term (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) * lam * Real.exp (-(lam ^ 2) * s)) (Ioi t) := by
  rcases eq_or_ne lam 0 with h0 | h0
  · subst h0; simp
  have hl2 : 0 < lam ^ 2 := by positivity
  have hb : IntegrableOn (fun s : ℝ => t ^ (-(1 / 2 : ℝ)) * |lam| * Real.exp (-(lam ^ 2) * s))
      (Ioi t) := (exp_neg_integrableOn_Ioi t hl2).const_mul _
  refine hb.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun s hs => ?_))
  · exact ((measurable_id.pow_const _).mul_const _).mul
      (Real.measurable_exp.comp (measurable_id.const_mul _)) |>.aestronglyMeasurable
  · have hs' : t < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp,
      abs_of_pos (Real.rpow_pos_of_pos (ht.trans hs') _)]
    have hle : s ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht hs'.le (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
      (Real.exp_pos _).le

/-- For one eigenvalue `λ` and `t > 0`:
`sign λ · erfc(|λ|√t) = π^{-1/2} ∫_t^∞ s^{-1/2} λ e^{-λ² s} ds`. -/
theorem sign_mul_erfc_eq_integral (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    (SignType.sign lam : ℝ) * erfc (|lam| * Real.sqrt t) =
      1 / Real.sqrt Real.pi *
        ∫ s in Ioi t, s ^ (-(1 / 2 : ℝ)) * lam * Real.exp (-(lam ^ 2) * s) := by
  rcases eq_or_ne lam 0 with h0 | h0
  · subst h0; simp
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  set f' : ℝ → ℝ := fun s =>
    (SignType.sign lam : ℝ) * (-(1 / Real.sqrt Real.pi) * s ^ (-(1 / 2 : ℝ)) * |lam| *
      Real.exp (-(|lam| ^ 2) * s))
  have hderiv : ∀ s ∈ Ici t, HasDerivAt (fun r => (SignType.sign lam : ℝ) *
      erfc (|lam| * Real.sqrt r)) (f' s) s := fun s hs =>
    (hasDerivAt_erfc_sqrt |lam| (ht.trans_le hs)).const_mul _
  have hint := integrableOn_rpow_mul_heat_term lam ht
  have hf'eq : f' = fun s => -(1 / Real.sqrt Real.pi) *
      (s ^ (-(1 / 2 : ℝ)) * lam * Real.exp (-(lam ^ 2) * s)) := by
    funext s
    simp only [f', sq_abs]
    have hl : (SignType.sign lam : ℝ) * |lam| = lam := sign_mul_abs lam
    linear_combination (-(1 / Real.sqrt Real.pi) * s ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(lam ^ 2) * s)) * hl
  have hf'int : IntegrableOn f' (Ioi t) := by rw [hf'eq]; exact hint.const_mul _
  have hlim : Tendsto (fun r => (SignType.sign lam : ℝ) * erfc (|lam| * Real.sqrt r)) atTop
      (𝓝 0) := by
    have : Tendsto (fun r => |lam| * Real.sqrt r) atTop atTop :=
      Real.tendsto_sqrt_atTop.const_mul_atTop (abs_pos.mpr h0)
    simpa using (tendsto_erfc_atTop.comp this).const_mul (SignType.sign lam : ℝ)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'int hlim
  rw [hf'eq, integral_const_mul] at h
  linear_combination h

/-! ### The one-dimensional APS heat kernels on `[0, ∞)` -/

/-- The free heat kernel `(4πt)^{-1/2} e^{-x²/4t}` of `-∂²` on the line. -/
noncomputable def freeHeatKernel (t x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t)

/-- Heat kernel of `-∂_u² + λ²` on `[0, ∞)` with the Dirichlet condition `f(0) = 0`. -/
noncomputable def dirichletHeatKernel (lam t u v : ℝ) : ℝ :=
  Real.exp (-(lam ^ 2) * t) * (freeHeatKernel t (u - v) - freeHeatKernel t (u + v))

/-- Heat kernel of `-∂_u² + λ²` on `[0, ∞)` with the Robin condition `f'(0) = |λ| f(0)`
(Neumann for `λ = 0`), APS I (2.17). -/
noncomputable def robinHeatKernel (lam t u v : ℝ) : ℝ :=
  Real.exp (-(lam ^ 2) * t) * (freeHeatKernel t (u - v) + freeHeatKernel t (u + v)) -
    |lam| * Real.exp (|lam| * (u + v)) *
      erfc ((u + v) / (2 * Real.sqrt t) + |lam| * Real.sqrt t)

/-- APS sign: `+1` on the spectral subspace `λ ≥ 0` cut off by the APS projection, `-1` else. -/
noncomputable def apsSign (lam : ℝ) : ℝ := if 0 ≤ lam then 1 else -1

/-- Heat kernel of `D*D` for one mode `D = ∂_u + λ` with the APS condition
`P_{≥0} f(0) = 0`: Dirichlet for `λ ≥ 0`, Robin `(∂_u + λ) f (0) = 0` for `λ < 0`. -/
noncomputable def apsHeatKernel (lam t u v : ℝ) : ℝ :=
  if 0 ≤ lam then dirichletHeatKernel lam t u v else robinHeatKernel lam t u v

/-- Heat kernel of `DD*` for one mode with the adjoint condition: Robin
`(-∂_u + λ) g (0) = 0` for `λ ≥ 0` (Neumann at `λ = 0`), Dirichlet for `λ < 0`. -/
noncomputable def apsHeatKernelAdj (lam t u v : ℝ) : ℝ :=
  if 0 ≤ lam then robinHeatKernel lam t u v else dirichletHeatKernel lam t u v

private theorem sqrt_four_pi_mul (t : ℝ) :
    Real.sqrt (4 * Real.pi * t) = 2 * Real.sqrt (Real.pi * t) := by
  rw [mul_assoc, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private theorem integrable_gauss_scaled {t : ℝ} (ht : 0 < t) :
    Integrable fun u : ℝ => Real.exp (-(1 / t) * u ^ 2) :=
  integrable_exp_neg_mul_sq (by positivity)

private theorem integral_gauss_scaled (t : ℝ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(1 / t) * u ^ 2) = Real.sqrt (Real.pi * t) / 2 := by
  rw [integral_gaussian_Ioi, div_div_eq_mul_div, div_one]

private theorem robin_exp_id (h u : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.exp (2 * h * u) * Real.exp (-(u / Real.sqrt t + h * Real.sqrt t) ^ 2) =
      Real.exp (-(1 / t) * u ^ 2) * Real.exp (-(h ^ 2) * t) := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  rw [hsq]
  ring

private theorem robin_term_nonneg {h t : ℝ} (hh : 0 ≤ h) (u : ℝ) :
    0 ≤ h * Real.exp (2 * h * u) * erfc (u / Real.sqrt t + h * Real.sqrt t) := by
  have := erfc_nonneg (u / Real.sqrt t + h * Real.sqrt t)
  positivity

private theorem robin_term_le {h t u : ℝ} (hh : 0 ≤ h) (ht : 0 < t) (hu : 0 ≤ u) :
    h * Real.exp (2 * h * u) * erfc (u / Real.sqrt t + h * Real.sqrt t) ≤
      2 * h * Real.exp (-(h ^ 2) * t) * Real.exp (-(1 / t) * u ^ 2) := by
  have hg0 : 0 ≤ u / Real.sqrt t + h * Real.sqrt t := by positivity
  calc h * Real.exp (2 * h * u) * erfc (u / Real.sqrt t + h * Real.sqrt t)
      ≤ h * Real.exp (2 * h * u) * (2 * Real.exp (-(u / Real.sqrt t + h * Real.sqrt t) ^ 2)) :=
        mul_le_mul_of_nonneg_left (erfc_le _ hg0) (by positivity)
    _ = 2 * h * (Real.exp (2 * h * u) *
        Real.exp (-(u / Real.sqrt t + h * Real.sqrt t) ^ 2)) := by ring
    _ = _ := by rw [robin_exp_id h u ht]; ring

private theorem integrableOn_robin_term {h t : ℝ} (hh : 0 ≤ h) (ht : 0 < t) :
    IntegrableOn (fun u => h * Real.exp (2 * h * u) * erfc (u / Real.sqrt t + h * Real.sqrt t))
      (Ioi 0) := by
  refine (((integrable_gauss_scaled ht).const_mul
    (2 * h * Real.exp (-(h ^ 2) * t))).integrableOn).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_))
  · exact Continuous.aestronglyMeasurable ((continuous_const.mul (by fun_prop)).mul
      (continuous_erfc.comp (by fun_prop)))
  · have hu' : (0 : ℝ) < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (robin_term_nonneg hh u)]
    exact robin_term_le hh ht hu'.le

/-- `∫₀^∞ h e^{2hu} erfc(u/√t + h√t) du = (e^{-h²t} - erfc(h√t))/2` for `h ≥ 0`, `t > 0`. -/
theorem integral_robin_correction {h t : ℝ} (hh : 0 ≤ h) (ht : 0 < t) :
    ∫ u in Ioi (0 : ℝ), h * Real.exp (2 * h * u) * erfc (u / Real.sqrt t + h * Real.sqrt t) =
      (Real.exp (-(h ^ 2) * t) - erfc (h * Real.sqrt t)) / 2 := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hπt : Real.sqrt (Real.pi * t) = Real.sqrt Real.pi * Real.sqrt t :=
    Real.sqrt_mul Real.pi_pos.le t
  set c : ℝ := Real.exp (-(h ^ 2) * t) / (Real.sqrt Real.pi * Real.sqrt t) with hc
  set P : ℝ → ℝ := fun u => h * Real.exp (2 * h * u) *
    erfc (u / Real.sqrt t + h * Real.sqrt t) with hP
  set Q : ℝ → ℝ := fun u => c * Real.exp (-(1 / t) * u ^ 2) with hQ
  set Φ : ℝ → ℝ := fun u => Real.exp (2 * h * u) *
    erfc (u / Real.sqrt t + h * Real.sqrt t) / 2 with hΦ
  have hΦd : ∀ u, HasDerivAt Φ (P u - Q u) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => u / Real.sqrt t + h * Real.sqrt t)
        (1 / Real.sqrt t) u := by
      simpa using ((hasDerivAt_id u).div_const (Real.sqrt t)).add_const (h * Real.sqrt t)
    have h2 := (hasDerivAt_erfc (u / Real.sqrt t + h * Real.sqrt t)).comp u h1
    have h3 : HasDerivAt (fun u => Real.exp (2 * h * u)) (Real.exp (2 * h * u) * (2 * h)) u := by
      simpa using ((hasDerivAt_id u).const_mul (2 * h)).exp
    have h4 := (h3.mul h2).div_const 2
    convert h4 using 1
    · funext y; rfl
    · have e1 := robin_exp_id h u ht
      simp only [Function.comp_apply, hP, hQ, hc]
      rw [show Real.exp (2 * h * u) * (-(2 / Real.sqrt Real.pi) *
          Real.exp (-(u / Real.sqrt t + h * Real.sqrt t) ^ 2) * (1 / Real.sqrt t)) =
          -(2 / (Real.sqrt Real.pi * Real.sqrt t)) * (Real.exp (2 * h * u) *
          Real.exp (-(u / Real.sqrt t + h * Real.sqrt t) ^ 2)) by field_simp, e1]
      field_simp
      ring
  have hPint : IntegrableOn P (Ioi 0) := integrableOn_robin_term hh ht
  have hQint : IntegrableOn Q (Ioi 0) := ((integrable_gauss_scaled ht).const_mul c).integrableOn
  have hlim : Tendsto Φ atTop (𝓝 0) := by
    have hup : Tendsto (fun u : ℝ => Real.exp (-(h ^ 2) * t) * Real.exp (-(1 / t) * u ^ 2))
        atTop (𝓝 0) := by
      have hneg : -(1 / t) < 0 := by
        have : 0 < 1 / t := by positivity
        linarith
      have : Tendsto (fun u : ℝ => -(1 / t) * u ^ 2) atTop atBot :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg hneg
      have h5 := (Real.tendsto_exp_atBot.comp this).const_mul (Real.exp (-(h ^ 2) * t))
      rw [mul_zero] at h5
      exact h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · exact Eventually.of_forall fun u => by
        simp only [hΦ]; have := erfc_nonneg (u / Real.sqrt t + h * Real.sqrt t); positivity
    · filter_upwards [eventually_ge_atTop 0] with u hu
      have hg0 : 0 ≤ u / Real.sqrt t + h * Real.sqrt t := by positivity
      have e1 := robin_exp_id h u ht
      calc Φ u = Real.exp (2 * h * u) * erfc (u / Real.sqrt t + h * Real.sqrt t) / 2 := rfl
        _ ≤ Real.exp (2 * h * u) * (2 * Real.exp (-(u / Real.sqrt t + h * Real.sqrt t) ^ 2))
            / 2 := by gcongr; exact erfc_le _ hg0
        _ = Real.exp (2 * h * u) * Real.exp (-(u / Real.sqrt t + h * Real.sqrt t) ^ 2) := by
            ring
        _ = _ := by rw [e1]; ring
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hΦd u) (hPint.sub hQint) hlim
  rw [integral_sub hPint hQint] at hFTC
  have hQval : ∫ u in Ioi (0 : ℝ), Q u = Real.exp (-(h ^ 2) * t) / 2 := by
    simp only [hQ]
    rw [integral_const_mul, integral_gauss_scaled t, hπt, hc]
    field_simp
  have hΦ0 : Φ 0 = erfc (h * Real.sqrt t) / 2 := by
    simp only [hΦ]; simp
  rw [hQval, hΦ0] at hFTC
  show ∫ u in Ioi (0 : ℝ), P u = _
  linear_combination hFTC

/-- Diagonal of Dirichlet minus Robin kernels. -/
private theorem dirichlet_sub_robin_diag (lam : ℝ) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    dirichletHeatKernel lam t u u - robinHeatKernel lam t u u =
      |lam| * Real.exp (2 * |lam| * u) * erfc (u / Real.sqrt t + |lam| * Real.sqrt t) -
        2 * Real.exp (-(lam ^ 2) * t) / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(1 / t) * u ^ 2) := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have e1 : (u + u) / (2 * Real.sqrt t) = u / Real.sqrt t := by field_simp; ring
  have e2 : -(u + u) ^ 2 / (4 * t) = -(1 / t) * u ^ 2 := by field_simp; ring
  simp only [dirichletHeatKernel, robinHeatKernel, freeHeatKernel, e1, e2]
  ring_nf

/-- **Trace of Dirichlet minus Robin** (one mode):
`∫₀^∞ (K_D - K_R)(t, u, u) du = -erfc(|λ|√t)/2`. -/
theorem integral_dirichlet_sub_robin (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ u in Ioi (0 : ℝ), (dirichletHeatKernel lam t u u - robinHeatKernel lam t u u) =
      -erfc (|lam| * Real.sqrt t) / 2 := by
  have hA := integrableOn_robin_term (abs_nonneg lam) ht
  have hB : IntegrableOn (fun u : ℝ => 2 * Real.exp (-(lam ^ 2) * t) /
      Real.sqrt (4 * Real.pi * t) * Real.exp (-(1 / t) * u ^ 2)) (Ioi 0) :=
    ((integrable_gauss_scaled ht).const_mul _).integrableOn
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => dirichlet_sub_robin_diag lam ht u),
    integral_sub hA hB, integral_robin_correction (abs_nonneg lam) ht, integral_const_mul,
    integral_gauss_scaled t, sqrt_four_pi_mul t, sq_abs]
  have hq : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  field_simp
  ring

/-- **APS trace identity for one mode** (APS I (2.21)–(2.23)):
`∫₀^∞ (K_{D*D} - K_{DD*})(t, u, u) du = -sign₊(λ) erfc(|λ|√t)/2`, with `sign₊(0) = +1`. -/
theorem integral_apsHeatKernel_sub (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ u in Ioi (0 : ℝ), (apsHeatKernel lam t u u - apsHeatKernelAdj lam t u u) =
      -apsSign lam * erfc (|lam| * Real.sqrt t) / 2 := by
  by_cases h : 0 ≤ lam
  · simp only [apsHeatKernel, apsHeatKernelAdj, apsSign, h, ↓reduceIte]
    rw [integral_dirichlet_sub_robin lam ht]
    ring
  · simp only [apsHeatKernel, apsHeatKernelAdj, apsSign, h, ↓reduceIte]
    have e : (fun u => robinHeatKernel lam t u u - dirichletHeatKernel lam t u u) =
        fun u => -(dirichletHeatKernel lam t u u - robinHeatKernel lam t u u) := by
      funext u; ring
    rw [e, integral_neg, integral_dirichlet_sub_robin lam ht]
    ring


/-! ### The kernels solve the heat equation with the APS boundary conditions -/

private theorem hasDerivAt_free_x {t : ℝ} (x : ℝ) :
    HasDerivAt (fun y => freeHeatKernel t y) (-x / (2 * t) * freeHeatKernel t x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / (4 * t)) (-(2 * x) / (4 * t)) x := by
    have := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).neg.div_const (4 * t)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · ring
    · simp only [Pi.neg_apply, Pi.mul_apply]; ring
  have h := h1.exp.div_const (Real.sqrt (4 * Real.pi * t))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
  rw [freeHeatKernel]
  ring

private theorem hasDerivAt_free_xx {t : ℝ} (x : ℝ) :
    HasDerivAt (fun y => -y / (2 * t) * freeHeatKernel t y)
      ((x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * freeHeatKernel t x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y / (2 * t)) (-1 / (2 * t)) x := by
    simpa using (hasDerivAt_id' x).neg.div_const (2 * t)
  have h := h1.mul (hasDerivAt_free_x (t := t) x)
  refine h.congr_deriv ?_
  rcases eq_or_ne t 0 with h0 | h0
  · simp [h0]
  field_simp
  ring

private theorem hasDerivAt_free_t {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => freeHeatKernel s x)
      ((x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * freeHeatKernel t x) t := by
  have hq : 0 < 4 * Real.pi * t := by positivity
  have h1 : HasDerivAt (fun s => -x ^ 2 / (4 * s)) (x ^ 2 / (4 * t ^ 2)) t := by
    have := (hasDerivAt_const t (-x ^ 2)).div ((hasDerivAt_id' t).const_mul 4)
      (by positivity : (4 : ℝ) * t ≠ 0)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · field_simp; ring
    · simp only [Pi.div_apply]
  have h2 : HasDerivAt (fun s => Real.sqrt (4 * Real.pi * s))
      (4 * Real.pi / (2 * Real.sqrt (4 * Real.pi * t))) t := by
    have := (Real.hasDerivAt_sqrt hq.ne').comp t ((hasDerivAt_id' t).const_mul (4 * Real.pi))
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · field_simp
    · simp only [Function.comp_apply]
  have h := h1.exp.div h2 (Real.sqrt_pos.mpr hq).ne'
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
  have hs : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t := Real.sq_sqrt hq.le
  have hs0 : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr hq
  rw [freeHeatKernel]
  set r := Real.sqrt (4 * Real.pi * t)
  field_simp
  linear_combination 4 * t * hs


private theorem robin_exp_id' (h u v : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.exp (h * (u + v)) * Real.exp (-((u + v) / (2 * Real.sqrt t) + h * Real.sqrt t) ^ 2) =
      Real.exp (-(u + v) ^ 2 / (4 * t) - h ^ 2 * t) := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  rw [← Real.exp_add]
  congr 1
  generalize Real.sqrt t = q at hq hsq
  subst hsq
  field_simp
  ring

private theorem hasDerivAt_robinX_u (h v : ℝ) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun y => Real.exp (h * (y + v)) * erfc ((y + v) / (2 * Real.sqrt t) +
        h * Real.sqrt t))
      (h * (Real.exp (h * (u + v)) * erfc ((u + v) / (2 * Real.sqrt t) + h * Real.sqrt t)) -
        Real.exp (-(u + v) ^ 2 / (4 * t) - h ^ 2 * t) / (Real.sqrt Real.pi * Real.sqrt t)) u := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hw : HasDerivAt (fun y : ℝ => (y + v) / (2 * Real.sqrt t) + h * Real.sqrt t)
      (1 / (2 * Real.sqrt t)) u := by
    simpa using (((hasDerivAt_id' u).add_const v).div_const (2 * Real.sqrt t)).add_const
      (h * Real.sqrt t)
  have he : HasDerivAt (fun y : ℝ => Real.exp (h * (y + v))) (Real.exp (h * (u + v)) * h) u := by
    simpa using (((hasDerivAt_id' u).add_const v).const_mul h).exp
  have hd := he.mul ((hasDerivAt_erfc _).comp u hw)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
  rw [← robin_exp_id' h u v ht]
  simp only [Function.comp_apply]
  generalize erfc ((u + v) / (2 * Real.sqrt t) + h * Real.sqrt t) = E
  generalize Real.exp (h * (u + v)) = A
  generalize Real.exp (-((u + v) / (2 * Real.sqrt t) + h * Real.sqrt t) ^ 2) = B
  field_simp
  ring

private theorem hasDerivAt_robinM_u (h v : ℝ) {t : ℝ} (u : ℝ) :
    HasDerivAt (fun y => Real.exp (-(y + v) ^ 2 / (4 * t) - h ^ 2 * t))
      (-(u + v) / (2 * t) * Real.exp (-(u + v) ^ 2 / (4 * t) - h ^ 2 * t)) u := by
  have h1 : HasDerivAt (fun y : ℝ => -(y + v) ^ 2 / (4 * t) - h ^ 2 * t)
      (-(2 * (u + v)) / (4 * t)) u := by
    have := ((((hasDerivAt_id' u).add_const v).mul ((hasDerivAt_id' u).add_const v)).neg.div_const
      (4 * t)).sub_const (h ^ 2 * t)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · ring
    · simp only [Pi.neg_apply, Pi.mul_apply]; ring
  refine (h1.exp.congr_deriv ?_)
  rcases eq_or_ne t 0 with h0 | h0
  · simp [h0]
  field_simp
  ring

private theorem hasDerivAt_robinX_t (h u v : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => Real.exp (h * (u + v)) * erfc ((u + v) / (2 * Real.sqrt s) +
        h * Real.sqrt s))
      (Real.exp (-(u + v) ^ 2 / (4 * t) - h ^ 2 * t) *
        ((u + v) / (2 * Real.sqrt Real.pi * t * Real.sqrt t) -
          h / (Real.sqrt Real.pi * Real.sqrt t))) t := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hw : HasDerivAt (fun s : ℝ => (u + v) / (2 * Real.sqrt s) + h * Real.sqrt s)
      (-(u + v) / (4 * t * Real.sqrt t) + h / (2 * Real.sqrt t)) t := by
    have := ((hasDerivAt_const t (u + v)).div (hs.const_mul 2) (by positivity)).add
      (hs.const_mul h)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · generalize Real.sqrt t = q at hq hsq
      subst hsq
      field_simp
      ring
    · simp only [Pi.add_apply, Pi.div_apply]
  have hd := ((hasDerivAt_erfc _).comp t hw).const_mul (Real.exp (h * (u + v)))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
  rw [← robin_exp_id' h u v ht]
  generalize Real.exp (h * (u + v)) = A
  generalize Real.exp (-((u + v) / (2 * Real.sqrt t) + h * Real.sqrt t) ^ 2) = B
  generalize Real.sqrt t = q at hq hsq
  subst hsq
  field_simp
  ring


private noncomputable def robinX (h t v y : ℝ) : ℝ :=
  Real.exp (h * (y + v)) * erfc ((y + v) / (2 * Real.sqrt t) + h * Real.sqrt t)

private noncomputable def robinM (h t v y : ℝ) : ℝ :=
  Real.exp (-(y + v) ^ 2 / (4 * t) - h ^ 2 * t)

private theorem robinHeatKernel_eq (lam t u v : ℝ) :
    robinHeatKernel lam t u v = Real.exp (-(|lam| ^ 2) * t) *
      (freeHeatKernel t (u - v) + freeHeatKernel t (u + v)) - |lam| * robinX |lam| t v u := by
  rw [robinHeatKernel, robinX, sq_abs]
  ring

private theorem hasDerivAt_exp_neg_sq_mul (h t : ℝ) :
    HasDerivAt (fun s => Real.exp (-(h ^ 2) * s)) (-(h ^ 2) * Real.exp (-(h ^ 2) * t)) t := by
  have := ((hasDerivAt_id' t).const_mul (-(h ^ 2))).exp
  refine this.congr_deriv ?_
  ring

private theorem hasDerivAt_free_x_sub {t : ℝ} (v x : ℝ) :
    HasDerivAt (fun y => freeHeatKernel t (y - v))
      (-(x - v) / (2 * t) * freeHeatKernel t (x - v)) x := by
  have := (hasDerivAt_free_x (t := t) (x - v)).comp x ((hasDerivAt_id' x).sub_const v)
  exact (this.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)

private theorem hasDerivAt_free_x_add {t : ℝ} (v x : ℝ) :
    HasDerivAt (fun y => freeHeatKernel t (y + v))
      (-(x + v) / (2 * t) * freeHeatKernel t (x + v)) x := by
  have := (hasDerivAt_free_x (t := t) (x + v)).comp x ((hasDerivAt_id' x).add_const v)
  exact (this.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)

private theorem hasDerivAt_free_xx_sub {t : ℝ} (v x : ℝ) :
    HasDerivAt (fun y => -(y - v) / (2 * t) * freeHeatKernel t (y - v))
      (((x - v) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * freeHeatKernel t (x - v)) x := by
  have := (hasDerivAt_free_xx (t := t) (x - v)).comp x ((hasDerivAt_id' x).sub_const v)
  exact (this.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)

private theorem hasDerivAt_free_xx_add {t : ℝ} (v x : ℝ) :
    HasDerivAt (fun y => -(y + v) / (2 * t) * freeHeatKernel t (y + v))
      (((x + v) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * freeHeatKernel t (x + v)) x := by
  have := (hasDerivAt_free_xx (t := t) (x + v)).comp x ((hasDerivAt_id' x).add_const v)
  exact (this.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)

/-- **The Robin kernel solves the heat equation** `∂_t K = ∂_u² K - λ² K` (for `t > 0`): its
`u`-derivative `K₁` exists everywhere, `K₁` is differentiable at `u` with derivative `K₂`, and
`∂_t K = K₂ - λ² K`. -/
theorem robinHeatKernel_heat (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    ∃ K₁ : ℝ → ℝ, (∀ x, HasDerivAt (fun y => robinHeatKernel lam t y v) (K₁ x) x) ∧
      ∃ K₂ : ℝ, HasDerivAt K₁ K₂ u ∧
        HasDerivAt (fun s => robinHeatKernel lam s u v)
          (K₂ - lam ^ 2 * robinHeatKernel lam t u v) t := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  refine ⟨fun x => Real.exp (-(|lam| ^ 2) * t) *
      (-(x - v) / (2 * t) * freeHeatKernel t (x - v) +
        -(x + v) / (2 * t) * freeHeatKernel t (x + v)) -
      |lam| * (|lam| * robinX |lam| t v x -
        robinM |lam| t v x / (Real.sqrt Real.pi * Real.sqrt t)),
    fun x => ?_, ?_⟩
  · have hX : HasDerivAt (robinX |lam| t v)
        (|lam| * robinX |lam| t v x - robinM |lam| t v x / (Real.sqrt Real.pi * Real.sqrt t)) x :=
      hasDerivAt_robinX_u |lam| v ht x
    have hd := (((hasDerivAt_free_x_sub (t := t) v x).add
      (hasDerivAt_free_x_add (t := t) v x)).const_mul (Real.exp (-(|lam| ^ 2) * t))).sub
      (hX.const_mul |lam|)
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [robinHeatKernel_eq]
  · have hX : HasDerivAt (robinX |lam| t v)
        (|lam| * robinX |lam| t v u - robinM |lam| t v u / (Real.sqrt Real.pi * Real.sqrt t)) u :=
      hasDerivAt_robinX_u |lam| v ht u
    have hM : HasDerivAt (robinM |lam| t v) (-(u + v) / (2 * t) * robinM |lam| t v u) u :=
      hasDerivAt_robinM_u |lam| v u
    have hd1 := (((hasDerivAt_free_xx_sub (t := t) v u).add
      (hasDerivAt_free_xx_add (t := t) v u)).const_mul (Real.exp (-(|lam| ^ 2) * t))).sub
      (((hX.const_mul |lam|).sub
        (hM.div_const (Real.sqrt Real.pi * Real.sqrt t))).const_mul |lam|)
    refine ⟨_, hd1, ?_⟩
    have hXt : HasDerivAt (fun s => robinX |lam| s v u)
        (robinM |lam| t v u * ((u + v) / (2 * Real.sqrt Real.pi * t * Real.sqrt t) -
          |lam| / (Real.sqrt Real.pi * Real.sqrt t))) t :=
      hasDerivAt_robinX_t |lam| u v ht
    have hd2 := ((hasDerivAt_exp_neg_sq_mul |lam| t).mul ((hasDerivAt_free_t ht (u - v)).add
      (hasDerivAt_free_t ht (u + v)))).sub (hXt.const_mul |lam|)
    refine (hd2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp only [Pi.add_apply]
      rw [robinHeatKernel_eq, ← sq_abs lam]
      field_simp
      ring
    · simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
      rw [robinHeatKernel_eq]

/-- **Robin boundary condition** `∂_u K(t, 0, v) = |λ| K(t, 0, v)`. -/
theorem robinHeatKernel_boundary (lam : ℝ) {t : ℝ} (ht : 0 < t) (v : ℝ) :
    HasDerivAt (fun y => robinHeatKernel lam t y v) (|lam| * robinHeatKernel lam t 0 v) 0 := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hX : HasDerivAt (robinX |lam| t v)
      (|lam| * robinX |lam| t v 0 - robinM |lam| t v 0 / (Real.sqrt Real.pi * Real.sqrt t)) 0 :=
    hasDerivAt_robinX_u |lam| v ht 0
  have hd := (((hasDerivAt_free_x_sub (t := t) v 0).add
    (hasDerivAt_free_x_add (t := t) v 0)).const_mul (Real.exp (-(|lam| ^ 2) * t))).sub
    (hX.const_mul |lam|)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · rw [robinHeatKernel_eq]
    have hG : freeHeatKernel t (0 - v) = freeHeatKernel t (0 + v) := by
      simp [freeHeatKernel]
    have hs : Real.sqrt (4 * Real.pi * t) = 2 * (Real.sqrt Real.pi * Real.sqrt t) := by
      rw [sqrt_four_pi_mul, Real.sqrt_mul Real.pi_pos.le]
    have hM : robinM |lam| t v 0 =
        Real.exp (-(|lam| ^ 2) * t) * Real.exp (-(0 + v) ^ 2 / (4 * t)) := by
      rw [robinM, ← Real.exp_add]; ring_nf
    rw [hG, hM]
    simp only [freeHeatKernel, hs]
    field_simp
    ring
  · simp only [Pi.sub_apply, Pi.add_apply]
    rw [robinHeatKernel_eq]

/-- **The Dirichlet kernel solves the heat equation** `∂_t K = ∂_u² K - λ² K` (for `t > 0`). -/
theorem dirichletHeatKernel_heat (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    ∃ K₁ : ℝ → ℝ, (∀ x, HasDerivAt (fun y => dirichletHeatKernel lam t y v) (K₁ x) x) ∧
      ∃ K₂ : ℝ, HasDerivAt K₁ K₂ u ∧
        HasDerivAt (fun s => dirichletHeatKernel lam s u v)
          (K₂ - lam ^ 2 * dirichletHeatKernel lam t u v) t := by
  refine ⟨fun x => Real.exp (-(lam ^ 2) * t) *
      (-(x - v) / (2 * t) * freeHeatKernel t (x - v) -
        -(x + v) / (2 * t) * freeHeatKernel t (x + v)), fun x => ?_, ?_⟩
  · have hd := ((hasDerivAt_free_x_sub (t := t) v x).sub
      (hasDerivAt_free_x_add (t := t) v x)).const_mul (Real.exp (-(lam ^ 2) * t))
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
  · have hd1 := ((hasDerivAt_free_xx_sub (t := t) v u).sub
      (hasDerivAt_free_xx_add (t := t) v u)).const_mul (Real.exp (-(lam ^ 2) * t))
    refine ⟨_, hd1, ?_⟩
    have hd2 := (hasDerivAt_exp_neg_sq_mul lam t).mul ((hasDerivAt_free_t ht (u - v)).sub
      (hasDerivAt_free_t ht (u + v)))
    refine (hd2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => rfl)
    simp only [Pi.sub_apply]
    rw [dirichletHeatKernel]
    ring

/-- **Dirichlet boundary condition** `K(t, 0, v) = 0`. -/
theorem dirichletHeatKernel_boundary (lam t v : ℝ) : dirichletHeatKernel lam t 0 v = 0 := by
  simp [dirichletHeatKernel, freeHeatKernel]

/-- The `D*D` kernel of one APS mode solves the heat equation `∂_t K = ∂_u² K - λ² K`. -/
theorem apsHeatKernel_heat (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    ∃ K₁ : ℝ → ℝ, (∀ x, HasDerivAt (fun y => apsHeatKernel lam t y v) (K₁ x) x) ∧
      ∃ K₂ : ℝ, HasDerivAt K₁ K₂ u ∧
        HasDerivAt (fun s => apsHeatKernel lam s u v)
          (K₂ - lam ^ 2 * apsHeatKernel lam t u v) t := by
  by_cases h : 0 ≤ lam
  · simpa only [apsHeatKernel, h, ↓reduceIte] using dirichletHeatKernel_heat lam ht u v
  · simpa only [apsHeatKernel, h, ↓reduceIte] using robinHeatKernel_heat lam ht u v

/-- The `DD*` kernel of one APS mode solves the heat equation `∂_t K = ∂_u² K - λ² K`. -/
theorem apsHeatKernelAdj_heat (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    ∃ K₁ : ℝ → ℝ, (∀ x, HasDerivAt (fun y => apsHeatKernelAdj lam t y v) (K₁ x) x) ∧
      ∃ K₂ : ℝ, HasDerivAt K₁ K₂ u ∧
        HasDerivAt (fun s => apsHeatKernelAdj lam s u v)
          (K₂ - lam ^ 2 * apsHeatKernelAdj lam t u v) t := by
  by_cases h : 0 ≤ lam
  · simpa only [apsHeatKernelAdj, h, ↓reduceIte] using robinHeatKernel_heat lam ht u v
  · simpa only [apsHeatKernelAdj, h, ↓reduceIte] using dirichletHeatKernel_heat lam ht u v

/-- **APS boundary condition for `D*D`** (`D = ∂_u + λ`): `K(t,0,v) = 0` if `λ ≥ 0`, and
`(∂_u + λ) K (t, 0, v) = 0` if `λ < 0`. -/
theorem apsHeatKernel_boundary (lam : ℝ) {t : ℝ} (ht : 0 < t) (v : ℝ) :
    (0 ≤ lam → apsHeatKernel lam t 0 v = 0) ∧
      (lam < 0 → HasDerivAt (fun y => apsHeatKernel lam t y v)
        (-lam * apsHeatKernel lam t 0 v) 0) := by
  refine ⟨fun h => by simp only [apsHeatKernel, h, ↓reduceIte, dirichletHeatKernel_boundary],
    fun h => ?_⟩
  have h' : ¬0 ≤ lam := not_le.mpr h
  simp only [apsHeatKernel, h', ↓reduceIte]
  have hb := robinHeatKernel_boundary lam ht v
  rwa [abs_of_neg h] at hb

/-- **APS boundary condition for `DD*`** (`D* = -∂_u + λ`): `(-∂_u + λ) K (t, 0, v) = 0` if
`λ ≥ 0` (Neumann at `λ = 0`), and `K(t,0,v) = 0` if `λ < 0`. -/
theorem apsHeatKernelAdj_boundary (lam : ℝ) {t : ℝ} (ht : 0 < t) (v : ℝ) :
    (0 ≤ lam → HasDerivAt (fun y => apsHeatKernelAdj lam t y v)
        (lam * apsHeatKernelAdj lam t 0 v) 0) ∧
      (lam < 0 → apsHeatKernelAdj lam t 0 v = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [apsHeatKernelAdj, h, ↓reduceIte]
    have hb := robinHeatKernel_boundary lam ht v
    rwa [abs_of_nonneg h] at hb
  · simp only [apsHeatKernelAdj, not_le.mpr h, ↓reduceIte, dirichletHeatKernel_boundary]


/-! ### Summing over a spectrum: the APS boundary term and the eta invariant -/

section Spectrum

variable {ι : Type*}

private theorem integral_norm_heat_term (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi t, ‖((s ^ (-(1 / 2 : ℝ)) * lam * Real.exp (-(lam ^ 2) * s) : ℝ) : ℂ)‖ =
      Real.sqrt Real.pi * ((SignType.sign |lam| : ℝ) * erfc (|lam| * Real.sqrt t)) := by
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h := sign_mul_erfc_eq_integral |lam| ht
  rw [abs_abs, sq_abs] at h
  rw [h]
  have e : ∀ s ∈ Ioi t, ‖((s ^ (-(1 / 2 : ℝ)) * lam * Real.exp (-(lam ^ 2) * s) : ℝ) : ℂ)‖ =
      s ^ (-(1 / 2 : ℝ)) * |lam| * Real.exp (-(lam ^ 2) * s) := by
    intro s hs
    have hs' : 0 < s := ht.trans hs
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp,
      abs_of_pos (Real.rpow_pos_of_pos hs' _)]
  rw [setIntegral_congr_fun measurableSet_Ioi e, ← mul_assoc, mul_one_div_cancel hπ.ne', one_mul]

private theorem sign_abs_mul_erfc_le (lam : ℝ) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hgap : lam = 0 ∨ c ≤ |lam|) :
    Real.sqrt Real.pi * ((SignType.sign |lam| : ℝ) * erfc (|lam| * Real.sqrt t)) ≤
      2 * Real.sqrt Real.pi / c * ‖(lam : ℂ) * ((Real.exp (-(lam ^ 2) * t) : ℝ) : ℂ)‖ := by
  rcases hgap with h | h
  · subst h; simp
  have hl : 0 < |lam| := hc.trans_le h
  rw [sign_pos hl, SignType.coe_one, one_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  have h1 := erfc_le (|lam| * Real.sqrt t) (by positivity)
  rw [mul_pow, sq_abs, Real.sq_sqrt ht.le] at h1
  have h2 : Real.exp (-(lam ^ 2 * t)) ≤ |lam| / c * Real.exp (-(lam ^ 2) * t) := by
    rw [neg_mul]
    have : 1 ≤ |lam| / c := (one_le_div hc).mpr h
    nlinarith [Real.exp_pos (-(lam ^ 2 * t))]
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  calc Real.sqrt Real.pi * erfc (|lam| * Real.sqrt t)
      ≤ Real.sqrt Real.pi * (2 * (|lam| / c * Real.exp (-(lam ^ 2) * t))) :=
        mul_le_mul_of_nonneg_left (h1.trans (by linarith)) hπ.le
    _ = _ := by ring

/-- **Spectral sum of the one-mode boundary terms.** For a gap spectrum with polynomial
growth and `t > 0`, `∑ sign λ · erfc(|λ|√t) = π^{-1/2} ∫_t^∞ s^{-1/2} Tr(D e^{-sD²}) ds`. -/
theorem hasSum_sign_mul_erfc [Countable ι] (lam : ι → ℝ) {c σ : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (hσ : Summable fun i => |lam i| ^ (-σ))
    {t : ℝ} (ht : 0 < t) :
    HasSum (fun i => (((SignType.sign (lam i) : ℝ) * erfc (|lam i| * Real.sqrt t) : ℝ) : ℂ))
      (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ s in Ioi t, ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * signedHeatTrace lam s) := by
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  set F : ι → ℝ → ℂ := fun i s =>
    ((s ^ (-(1 / 2 : ℝ)) * lam i * Real.exp (-(lam i ^ 2) * s) : ℝ) : ℂ) with hF
  have hF_int : ∀ i, Integrable (F i) (volume.restrict (Ioi t)) := fun i =>
    (integrableOn_rpow_mul_heat_term (lam i) ht).ofReal
  have hF_sum : Summable fun i => ∫ s in Ioi t, ‖F i s‖ := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun s => norm_nonneg _)
      (fun i => ?_) ((summable_norm_heat_of_gap lam hc hgap hσ ht).mul_left
        (2 * Real.sqrt Real.pi / c))
    simp only [hF]
    rw [integral_norm_heat_term (lam i) ht]
    exact sign_abs_mul_erfc_le (lam i) hc ht (hgap i)
  have h := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hval : ∀ i, ∫ s in Ioi t, F i s =
      ((Real.sqrt Real.pi : ℝ) : ℂ) *
        (((SignType.sign (lam i) : ℝ) * erfc (|lam i| * Real.sqrt t) : ℝ) : ℂ) := by
    intro i
    simp only [hF]
    rw [integral_complex_ofReal, sign_mul_erfc_eq_integral (lam i) ht, ← Complex.ofReal_mul,
      ← mul_assoc, mul_one_div_cancel hπ.ne', one_mul]
  have hsum : ∀ s, ∑' i, F i s = ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * signedHeatTrace lam s := by
    intro s
    rw [signedHeatTrace, ← tsum_mul_left]
    congr 1
    funext i
    simp only [hF]
    push_cast
    ring
  simp only [hval, hsum] at h
  have h2 := h.mul_left (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹)
  have hπc : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπ.ne'
  simpa [← mul_assoc, inv_mul_cancel₀ hπc] using h2

private theorem tendsto_integral_Ioi_nhdsGT {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun t => ∫ s in Ioi t, g s) (𝓝[>] 0) (𝓝 (∫ s in Ioi (0 : ℝ), g s)) := by
  have hmeas := hg.aestronglyMeasurable
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (l := 𝓝[>] (0 : ℝ)) (F := fun t s => (Ioi t).indicator g s) (f := g) (fun s => ‖g s‖)
    (Eventually.of_forall fun t => hmeas.indicator measurableSet_Ioi)
    (Eventually.of_forall fun t => Eventually.of_forall fun s => norm_indicator_le_norm_self _ _)
    hg.norm
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s (hs : 0 < s) => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hs] with t ht
      exact (indicator_of_mem (show s ∈ Ioi t from ht.2) g).symm))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_eq_right.mpr ht.le]

/-- **Small-time limit (APS I §2–3).** For a gap spectrum with polynomial growth and a
small-time bound `Tr(D e^{-tD²}) = O(t^{-b})`, `b < 1/2`,
`∑ sign λ · erfc(|λ|√t) → η(0)` as `t → 0⁺`. -/
theorem tendsto_tsum_sign_mul_erfc [Countable ι] (lam : ι → ℝ) {c σ b : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (hσ : Summable fun i => |lam i| ^ (-σ))
    (hb : signedHeatTrace lam =O[𝓝[>] 0] (· ^ (-b))) (hb' : b < 1 / 2) :
    Tendsto (fun t => ∑' i, (((SignType.sign (lam i) : ℝ) * erfc (|lam i| * Real.sqrt t) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (spectralEtaZero lam)) := by
  rw [spectralEtaZero_eq_integral]
  have hg := integrableOn_spectralEtaZero_integrand lam hc hgap hσ hb hb'
  refine ((tendsto_integral_Ioi_nhdsGT hg).const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (hasSum_sign_mul_erfc lam hc hgap hσ ht).tsum_eq.symm

private theorem apsSign_mul_erfc (lam : ℝ) (t : ℝ) :
    -apsSign lam * erfc (|lam| * Real.sqrt t) / 2 =
      -((SignType.sign lam : ℝ) * erfc (|lam| * Real.sqrt t) + if lam = 0 then 1 else 0) / 2 := by
  rcases lt_trichotomy lam 0 with h | h | h
  · simp [apsSign, h.ne, not_le.mpr h, sign_neg h]
  · simp [apsSign, h]
  · simp [apsSign, h.ne', h.le, sign_pos h]

private theorem hasSum_kernel_indicator (lam : ι → ℝ) [Finite {i // lam i = 0}] :
    HasSum (fun i => ((if lam i = 0 then 1 else 0 : ℝ) : ℂ)) (spectralKernelDim lam : ℂ) := by
  have hfin : ({i | lam i = 0} : Set ι).Finite :=
    Set.finite_coe_iff.mp (inferInstanceAs (Finite {i // lam i = 0}))
  have h : HasSum (fun i => ((if lam i = 0 then 1 else 0 : ℝ) : ℂ))
      (∑ i ∈ hfin.toFinset, ((if lam i = 0 then 1 else 0 : ℝ) : ℂ)) :=
    hasSum_sum_of_ne_finset_zero (fun i hi => by
      have : ¬lam i = 0 := by simpa using hi
      simp [this])
  convert h using 1
  rw [Finset.sum_congr rfl (fun i hi => by
    have : lam i = 0 := by simpa using hi
    simp [this] : ∀ i ∈ hfin.toFinset, ((if lam i = 0 then 1 else 0 : ℝ) : ℂ) = 1)]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, spectralKernelDim,
    show Nat.card {i // lam i = 0} = ({i | lam i = 0} : Set ι).ncard from rfl,
    Set.ncard_eq_toFinset_card _ hfin]

/-- **The APS boundary term converges to minus the reduced eta invariant.** Summing the
one-mode trace differences `-sign₊(λ) erfc(|λ|√t)/2` (zero modes counted with `sign₊ 0 = +1`,
from the APS projection onto `λ ≥ 0`) gives `-(η(0) + h)/2` as `t → 0⁺`. -/
theorem tendsto_tsum_apsSign_mul_erfc [Countable ι] (lam : ι → ℝ) [Finite {i // lam i = 0}]
    {c σ b : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (hσ : Summable fun i => |lam i| ^ (-σ))
    (hb : signedHeatTrace lam =O[𝓝[>] 0] (· ^ (-b))) (hb' : b < 1 / 2) :
    Tendsto (fun t => ∑' i, ((-apsSign (lam i) * erfc (|lam i| * Real.sqrt t) / 2 : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-reducedSpectralEtaZero lam)) := by
  have hK := hasSum_kernel_indicator lam
  have hlim := ((tendsto_tsum_sign_mul_erfc lam hc hgap hσ hb hb').add_const
    (spectralKernelDim lam : ℂ)).neg.div_const 2
  rw [reducedSpectralEtaZero, ← neg_div]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hS := hasSum_sign_mul_erfc lam hc hgap hσ ht
  rw [← hK.tsum_eq, ← hS.summable.tsum_add hK.summable, ← tsum_neg,
    ← tsum_div_const]
  congr 1
  funext i
  rw [apsSign_mul_erfc]
  push_cast
  ring

/-! ### B05 on coefficients: which `e^{-uλ}` modes are square integrable -/

/-- **Extended `L²` solutions on the half-cylinder.** A formal solution
`f(u) = ∑ a_i e^{-u λ_i} φ_i` of `(∂_u + A) f = 0` (with orthonormal `φ_i`) has
`‖f‖²_{L²} = ∫₀^∞ ∑ e^{-2uλ_i} a_i² du`; for a gap spectrum and square-summable coefficients it
is finite iff `a_i = 0` whenever `λ_i ≤ 0` (a `λ = 0` mode is constant in `u`, not integrable). -/
theorem lintegral_mode_sum_lt_top_iff [Countable ι] (lam a : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (ha : Summable fun i => a i ^ 2) :
    (∫⁻ u in Ioi (0 : ℝ), ∑' i, ENNReal.ofReal (Real.exp (-2 * lam i * u) * a i ^ 2)) < ⊤ ↔
      ∀ i, lam i ≤ 0 → a i = 0 := by
  constructor
  · intro hfin i hi
    by_contra hai
    have hpos : 0 < a i ^ 2 := by positivity
    have h1 : ∫⁻ _ in Ioi (0 : ℝ), ENNReal.ofReal (a i ^ 2) ≤
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * lam i * u) * a i ^ 2) := by
      refine setLIntegral_mono (by fun_prop) (fun u (hu : 0 < u) => ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      have : 1 ≤ Real.exp (-2 * lam i * u) := Real.one_le_exp (by nlinarith)
      nlinarith
    have h2 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * lam i * u) * a i ^ 2) ≤
        ∫⁻ u in Ioi (0 : ℝ), ∑' j, ENNReal.ofReal (Real.exp (-2 * lam j * u) * a j ^ 2) :=
      lintegral_mono fun u => ENNReal.le_tsum (f := fun j =>
        ENNReal.ofReal (Real.exp (-2 * lam j * u) * a j ^ 2)) i
    rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne'] at h1
    exact absurd (lt_of_le_of_lt (h1.trans h2) hfin) (lt_irrefl _)
  · intro hcond
    rw [lintegral_tsum (fun i => by fun_prop)]
    have hbound : ∀ i, ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * lam i * u) * a i ^ 2) ≤
        ENNReal.ofReal (a i ^ 2 / (2 * c)) := by
      intro i
      by_cases hai : a i = 0
      · simp [hai]
      have hl : c ≤ lam i := by
        rcases hgap i with h | h
        · exact absurd (hcond i h.le) hai
        · have : 0 < lam i := by
            by_contra hn; exact hai (hcond i (not_lt.mp hn))
          rwa [abs_of_pos this] at h
      have hint : IntegrableOn (fun u : ℝ => a i ^ 2 * Real.exp (-(2 * c) * u)) (Ioi 0) :=
        (exp_neg_integrableOn_Ioi 0 (by positivity)).const_mul _
      calc ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * lam i * u) * a i ^ 2)
          ≤ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (a i ^ 2 * Real.exp (-(2 * c) * u)) := by
            refine setLIntegral_mono (by fun_prop) (fun u (hu : 0 < u) => ?_)
            refine ENNReal.ofReal_le_ofReal ?_
            have : Real.exp (-2 * lam i * u) ≤ Real.exp (-(2 * c) * u) :=
              Real.exp_le_exp.mpr (by nlinarith)
            nlinarith [sq_nonneg (a i)]
        _ = ENNReal.ofReal (∫ u in Ioi (0 : ℝ), a i ^ 2 * Real.exp (-(2 * c) * u)) :=
            (ofReal_integral_eq_lintegral_ofReal hint
              (Eventually.of_forall fun u => by positivity)).symm
        _ = ENNReal.ofReal (a i ^ 2 / (2 * c)) := by
            rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
            congr 1
            field_simp
            simp
    calc ∑' i, ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * lam i * u) * a i ^ 2)
        ≤ ∑' i, ENNReal.ofReal (a i ^ 2 / (2 * c)) := ENNReal.tsum_le_tsum hbound
      _ = ENNReal.ofReal (∑' i, a i ^ 2 / (2 * c)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (ha.div_const _)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

end Spectrum


/-! ### Summing the trace identity over the spectrum (Fubini) -/

section Fubini

variable {ι : Type*}

/-- Explicit diagonal of `D*D` minus `DD*` for one mode. -/
private theorem apsHeatKernel_sub_diag (lam : ℝ) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    apsHeatKernel lam t u u - apsHeatKernelAdj lam t u u = apsSign lam *
      (|lam| * Real.exp (2 * |lam| * u) * erfc (u / Real.sqrt t + |lam| * Real.sqrt t) -
        2 * Real.exp (-(lam ^ 2) * t) / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(1 / t) * u ^ 2)) := by
  rw [← dirichlet_sub_robin_diag lam ht u]
  by_cases h : 0 ≤ lam
  · simp only [apsHeatKernel, apsHeatKernelAdj, apsSign, h, ↓reduceIte]; ring
  · simp only [apsHeatKernel, apsHeatKernelAdj, apsSign, h, ↓reduceIte]; ring

private theorem continuous_aps_diag (lam : ℝ) (t : ℝ) :
    Continuous fun u : ℝ => apsSign lam *
      (|lam| * Real.exp (2 * |lam| * u) * erfc (u / Real.sqrt t + |lam| * Real.sqrt t) -
        2 * Real.exp (-(lam ^ 2) * t) / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(1 / t) * u ^ 2)) :=
  continuous_const.mul (((continuous_const.mul (by fun_prop)).mul
    (continuous_erfc.comp (by fun_prop))).sub (continuous_const.mul (by fun_prop)))

/-- Gaussian bound for one mode of the diagonal difference, for `u ≥ 0`. -/
private theorem abs_aps_diag_le (lam : ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    |apsHeatKernel lam t u u - apsHeatKernelAdj lam t u u| ≤
      (2 * |lam| + 2 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(lam ^ 2) * t) *
        Real.exp (-(1 / t) * u ^ 2) := by
  have hsgn : |apsSign lam| = 1 := by unfold apsSign; split_ifs <;> simp
  have h1 := robin_term_le (abs_nonneg lam) ht hu
  have h0 := robin_term_nonneg (t := t) (abs_nonneg lam) u
  rw [sq_abs] at h1
  have hg : 0 ≤ 2 * Real.exp (-(lam ^ 2) * t) / Real.sqrt (4 * Real.pi * t) *
      Real.exp (-(1 / t) * u ^ 2) := by positivity
  rw [apsHeatKernel_sub_diag lam ht, abs_mul, hsgn, one_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h0, abs_of_nonneg hg]
  calc _ ≤ 2 * |lam| * Real.exp (-(lam ^ 2) * t) * Real.exp (-(1 / t) * u ^ 2) +
        2 * Real.exp (-(lam ^ 2) * t) / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(1 / t) * u ^ 2) := by linarith
    _ = _ := by ring

private theorem summable_aps_coeff (lam : ι → ℝ) [Finite {i // lam i = 0}]
    {c σ : ℝ} (hc : 0 < c) (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|)
    (hσ : Summable fun i => |lam i| ^ (-σ)) {t : ℝ} (ht : 0 < t) :
    Summable fun i => (2 * |lam i| + 2 / Real.sqrt (4 * Real.pi * t)) *
      Real.exp (-(lam i ^ 2) * t) := by
  have hN := summable_norm_heat_of_gap lam hc hgap hσ ht
  have hK : Summable fun i => (if lam i = 0 then 1 else 0 : ℝ) :=
    Complex.summable_ofReal.mp (hasSum_kernel_indicator lam).summable
  have hnorm : ∀ i, ‖(lam i : ℂ) * ((Real.exp (-(lam i ^ 2) * t) : ℝ) : ℂ)‖ =
      |lam i| * Real.exp (-(lam i ^ 2) * t) := fun i => by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.abs_exp]
  have hk : 0 ≤ 2 / Real.sqrt (4 * Real.pi * t) := by positivity
  generalize 2 / Real.sqrt (4 * Real.pi * t) = k at hk ⊢
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    ((hN.mul_left (2 + k / c)).add (hK.mul_left k))
  simp only [hnorm]
  rcases hgap i with h | h
  · simp [h]
  · have hl : lam i ≠ 0 := abs_pos.mp (hc.trans_le h)
    simp only [hl, ↓reduceIte, mul_zero, add_zero]
    have he := Real.exp_pos (-(lam i ^ 2) * t)
    have h1 : 1 ≤ |lam i| / c := (one_le_div hc).mpr h
    have : k * Real.exp (-(lam i ^ 2) * t) ≤ k / c * (|lam i| * Real.exp (-(lam i ^ 2) * t)) := by
      calc k * Real.exp (-(lam i ^ 2) * t) = k * Real.exp (-(lam i ^ 2) * t) * 1 := by ring
        _ ≤ k * Real.exp (-(lam i ^ 2) * t) * (|lam i| / c) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by field_simp
    nlinarith

/-- **Mode-summed diagonal difference, integrated.** For a gap spectrum with polynomial
growth and finitely many zero modes, for `t > 0` the series
`u ↦ ∑ᵢ (K_{D*D} - K_{DD*})(λᵢ, t, u, u)` is integrable on `(0, ∞)`, and its integral is
`∑ᵢ -sign₊(λᵢ) erfc(|λᵢ|√t)/2` (the sum and the `u`-integral commute). -/
theorem hasSum_integral_apsHeatKernel_sub [Countable ι] (lam : ι → ℝ) [Finite {i // lam i = 0}]
    {c σ : ℝ} (hc : 0 < c) (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|)
    (hσ : Summable fun i => |lam i| ^ (-σ)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => ∑' i, (apsHeatKernel (lam i) t u u - apsHeatKernelAdj (lam i) t u u))
        (Ioi 0) ∧
      HasSum (fun i => -apsSign (lam i) * erfc (|lam i| * Real.sqrt t) / 2)
        (∫ u in Ioi (0 : ℝ), ∑' i, (apsHeatKernel (lam i) t u u - apsHeatKernelAdj (lam i) t u u)) := by
  set F : ι → ℝ → ℝ := fun i u => apsHeatKernel (lam i) t u u - apsHeatKernelAdj (lam i) t u u
    with hF
  set a : ι → ℝ := fun i => (2 * |lam i| + 2 / Real.sqrt (4 * Real.pi * t)) *
    Real.exp (-(lam i ^ 2) * t) with ha
  have hasum : Summable a := summable_aps_coeff lam hc hgap hσ ht
  have hgint := integrable_gauss_scaled ht
  have hbound : ∀ i, ∀ u ∈ Ioi (0 : ℝ), ‖F i u‖ ≤ a i * Real.exp (-(1 / t) * u ^ 2) :=
    fun i u (hu : 0 < u) => by rw [Real.norm_eq_abs]; exact abs_aps_diag_le (lam i) ht hu.le
  have hFcont : ∀ i, Continuous (F i) := fun i => by
    have e : F i = fun u => apsSign (lam i) *
        (|lam i| * Real.exp (2 * |lam i| * u) * erfc (u / Real.sqrt t + |lam i| * Real.sqrt t) -
          2 * Real.exp (-(lam i ^ 2) * t) / Real.sqrt (4 * Real.pi * t) *
            Real.exp (-(1 / t) * u ^ 2)) := funext fun u => apsHeatKernel_sub_diag (lam i) ht u
    rw [e]; exact continuous_aps_diag (lam i) t
  have hFint : ∀ i, Integrable (F i) (volume.restrict (Ioi 0)) := fun i =>
    ((hgint.const_mul (a i)).integrableOn).mono' (hFcont i).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (hbound i)))
  have hFsum : Summable fun i => ∫ u in Ioi (0 : ℝ), ‖F i u‖ := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun u => norm_nonneg _)
      (fun i => ?_) (hasum.mul_right (Real.sqrt (Real.pi * t) / 2))
    calc ∫ u in Ioi (0 : ℝ), ‖F i u‖ ≤ ∫ u in Ioi (0 : ℝ), a i * Real.exp (-(1 / t) * u ^ 2) :=
          setIntegral_mono_on (hFint i).norm (hgint.const_mul (a i)).integrableOn
            measurableSet_Ioi (hbound i)
      _ = a i * (Real.sqrt (Real.pi * t) / 2) := by
          rw [integral_const_mul, integral_gauss_scaled t]
  have hcont : ContinuousOn (fun u => ∑' i, F i u) (Ioi 0) :=
    continuousOn_tsum (fun i => (hFcont i).continuousOn) hasum (fun i u hu => (hbound i u hu).trans
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
        have : 0 ≤ 1 / t := by positivity
        nlinarith [sq_nonneg u]))))
  have hsumint : IntegrableOn (fun u => ∑' i, F i u) (Ioi 0) := by
    refine ((hgint.const_mul (∑' i, a i)).integrableOn).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_))
    have hs : Summable fun i => a i * Real.exp (-(1 / t) * u ^ 2) := hasum.mul_right _
    calc ‖∑' i, F i u‖ ≤ ∑' i, ‖F i u‖ :=
          norm_tsum_le_tsum_norm (hs.of_nonneg_of_le (fun i => norm_nonneg _) (hbound · u hu))
      _ ≤ ∑' i, a i * Real.exp (-(1 / t) * u ^ 2) :=
          (hs.of_nonneg_of_le (fun i => norm_nonneg _) (hbound · u hu)).tsum_le_tsum
            (hbound · u hu) hs
      _ = (∑' i, a i) * Real.exp (-(1 / t) * u ^ 2) := tsum_mul_right
  refine ⟨hsumint, ?_⟩
  have h := hasSum_integral_of_summable_integral_norm hFint hFsum
  simpa only [hF, integral_apsHeatKernel_sub _ ht] using h

/-- **APS boundary term from the summed kernels.** Under the hypotheses of the eta library
(gap, polynomial growth, small-time bound with `b < 1/2`) and finitely many zero modes,
`∫₀^∞ ∑ᵢ (K_{D*D} - K_{DD*})(λᵢ, t, u, u) du → -(η(0) + h)/2` as `t → 0⁺`. -/
theorem tendsto_integral_tsum_apsHeatKernel_sub [Countable ι] (lam : ι → ℝ)
    [Finite {i // lam i = 0}] {c σ b : ℝ} (hc : 0 < c) (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|)
    (hσ : Summable fun i => |lam i| ^ (-σ))
    (hb : signedHeatTrace lam =O[𝓝[>] 0] (· ^ (-b))) (hb' : b < 1 / 2) :
    Tendsto (fun t => ((∫ u in Ioi (0 : ℝ),
        ∑' i, (apsHeatKernel (lam i) t u u - apsHeatKernelAdj (lam i) t u u) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-reducedSpectralEtaZero lam)) := by
  refine (tendsto_tsum_apsSign_mul_erfc lam hc hgap hσ hb hb').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [← (hasSum_integral_apsHeatKernel_sub lam hc hgap hσ ht).2.tsum_eq, Complex.ofReal_tsum]

end Fubini

end IndexTheory.SpectralEta

import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Spectral eta function of a real spectrum

For a real spectrum `lam : ι → ℝ` counted with multiplicity, the eta function
`η(s) = Σ sign(λ) |λ|^{-s}` and its relation to the Mellin transform of the signed heat trace
`Σ λ e^{-tλ²}`. Under a spectral gap, polynomial eigenvalue growth and a small-time bound
`O(t^{-b})` with `b < 1/2`, the eta function continues analytically to a neighbourhood of
`0`; `spectralEtaZero` is its value there. Calibrations: reindexing, orientation reversal,
symmetric and finite spectra, the reduced eta invariant `(η + dim ker)/2` and additivity over
disjoint unions. The odd Hurwitz zeta function satisfies `hurwitzZetaOdd a 0 = 1/2 - a`
for `0 < a < 1`, which gives the eta invariant of the spectrum `n + a`, `n ∈ ℤ`.
-/
open Set Filter Topology Asymptotics MeasureTheory HurwitzZeta

namespace IndexTheory.SpectralEta

variable {ι : Type*}

/-- The eta Dirichlet series `∑ sign(λ) |λ|^{-s}` of a real spectrum listed with multiplicity. -/
noncomputable def spectralEta (lam : ι → ℝ) (s : ℂ) : ℂ :=
  ∑' i, (SignType.sign (lam i) : ℂ) / ((|lam i| : ℝ) : ℂ) ^ s

/-- The signed heat trace `∑ λ exp(-t λ²)`, i.e. `Tr (D exp (-t D²))`. -/
noncomputable def signedHeatTrace (lam : ι → ℝ) (t : ℝ) : ℂ :=
  ∑' i, (lam i : ℂ) * ((Real.exp (-(lam i ^ 2) * t) : ℝ) : ℂ)

/-- A zero eigenvalue contributes nothing to the eta series, for every `s`. -/
theorem spectralEta_term_zero (s : ℂ) :
    (SignType.sign (0 : ℝ) : ℂ) / ((|(0 : ℝ)| : ℝ) : ℂ) ^ s = 0 := by
  simp

/-- The termwise identity behind the Mellin representation. -/
private theorem gamma_mul_div_cpow_eq (x : ℝ) (s : ℂ) :
    Complex.Gamma ((s + 1) / 2) * (x : ℂ) / ((x ^ 2 : ℝ) : ℂ) ^ ((s + 1) / 2) =
      Complex.Gamma ((s + 1) / 2) *
        ((SignType.sign x : ℂ) / ((|x| : ℝ) : ℂ) ^ s) := by
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  have ha : (0 : ℝ) < |x| := abs_pos.mpr h
  have hc : ((|x| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hsq : ((x ^ 2 : ℝ) : ℂ) = ((|x| : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) := by
    rw [← sq_abs, sq, Complex.ofReal_mul]
  have hpow : ((x ^ 2 : ℝ) : ℂ) ^ ((s + 1) / 2) = ((|x| : ℝ) : ℂ) ^ s * ((|x| : ℝ) : ℂ) := by
    rw [hsq, Complex.mul_cpow_ofReal_nonneg ha.le ha.le, ← Complex.cpow_add _ _ hc,
      add_halves, Complex.cpow_add _ _ hc, Complex.cpow_one]
  have hx : (x : ℂ) = (SignType.sign x : ℂ) * ((|x| : ℝ) : ℂ) := by
    conv_lhs => rw [← sign_mul_abs x]
    rw [Complex.ofReal_mul, ← Complex.ofRealHom_eq_coe, SignType.map_cast]
  have hs : ((|x| : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl hc
  rw [hpow, hx]
  field_simp

/-- For a nonzero real `x`, the summability weight of `hasSum_mellin` is `|x|^{-σ}`. -/
private theorem norm_div_rpow_eq {x : ℝ} (hx : x ≠ 0) (σ : ℝ) :
    ‖(x : ℂ)‖ / (x ^ 2) ^ ((σ + 1) / 2) = |x| ^ (-σ) := by
  have ha : (0 : ℝ) < |x| := abs_pos.mpr hx
  rw [Complex.norm_real, Real.norm_eq_abs, ← sq_abs, ← Real.rpow_natCast,
    ← Real.rpow_mul ha.le, Nat.cast_ofNat,
    show (2 : ℝ) * ((σ + 1) / 2) = 1 + σ by ring, Real.rpow_add ha, Real.rpow_one,
    Real.rpow_neg ha.le]
  field_simp

private theorem norm_div_rpow_le (x σ : ℝ) :
    ‖(x : ℂ)‖ / (x ^ 2) ^ ((σ + 1) / 2) ≤ |x| ^ (-σ) := by
  rcases eq_or_ne x 0 with h | h
  · subst h
    simp only [Complex.ofReal_zero, norm_zero, zero_div]
    exact Real.rpow_nonneg (abs_nonneg _) _
  exact (norm_div_rpow_eq h σ).le

private theorem gamma_mul_spectralEta_eq_mellin_aux [Countable ι] (lam : ι → ℝ) {s : ℂ}
    (hs : -1 < s.re)
    (hheat : ∀ t ∈ Ioi (0 : ℝ),
      Summable fun i => (lam i : ℂ) * ((Real.exp (-(lam i ^ 2) * t) : ℝ) : ℂ))
    (hW : Summable fun i => ‖(lam i : ℂ)‖ / (lam i ^ 2) ^ ((s.re + 1) / 2)) :
    Complex.Gamma ((s + 1) / 2) * spectralEta lam s =
      mellin (signedHeatTrace lam) ((s + 1) / 2) := by
  have hw : 0 < ((s + 1) / 2).re := by
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
    linarith
  have hre : ((s + 1) / 2).re = (s.re + 1) / 2 := by
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
  have h := hasSum_mellin (a := fun i => (lam i : ℂ)) (p := fun i => lam i ^ 2)
    (F := signedHeatTrace lam) (s := (s + 1) / 2)
    (fun i => by
      rcases eq_or_ne (lam i) 0 with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (by positivity))
    hw (fun t ht => (hheat t ht).hasSum) (by rw [hre]; exact hW)
  rw [← h.tsum_eq, spectralEta, ← tsum_mul_left]
  congr 1
  ext i
  exact (gamma_mul_div_cpow_eq (lam i) s).symm

/-- **Mellin representation of eta** in its convergence region: for `-1 < re s`, if the heat
series converges for every `t > 0` and `∑ |λ|^{-re s}` converges, then
`Γ((s+1)/2) η(s) = ∫₀^∞ t^{(s-1)/2} Tr (D e^{-tD²}) dt`. -/
theorem gamma_mul_spectralEta_eq_mellin [Countable ι] (lam : ι → ℝ) {s : ℂ}
    (hs : -1 < s.re)
    (hheat : ∀ t ∈ Ioi (0 : ℝ),
      Summable fun i => (lam i : ℂ) * ((Real.exp (-(lam i ^ 2) * t) : ℝ) : ℂ))
    (hsum : Summable fun i => |lam i| ^ (-s.re)) :
    Complex.Gamma ((s + 1) / 2) * spectralEta lam s =
      mellin (signedHeatTrace lam) ((s + 1) / 2) :=
  gamma_mul_spectralEta_eq_mellin_aux lam hs hheat
    (Summable.of_nonneg_of_le (fun i => by positivity) (fun i => norm_div_rpow_le (lam i) s.re)
      hsum)

/-- The same identity with the `π`-normalized heat trace `∑ λ exp(-πλ²t) = signedHeatTrace lam (π t)`
and Deligne's `Γ_ℝ`; this is the form of `hasSum_mellin_pi_mul_sq'` (re-verified here, and valid
for `-1 < re s`). -/
theorem gammaℝ_mul_spectralEta_eq_mellin_pi [Countable ι] (lam : ι → ℝ) {s : ℂ}
    (hs : -1 < s.re)
    (hheat : ∀ t ∈ Ioi (0 : ℝ),
      Summable fun i => (lam i : ℂ) * ((Real.exp (-(lam i ^ 2) * t) : ℝ) : ℂ))
    (hsum : Summable fun i => |lam i| ^ (-s.re)) :
    Complex.Gammaℝ (s + 1) * spectralEta lam s =
      mellin (fun t => signedHeatTrace lam (Real.pi * t)) ((s + 1) / 2) := by
  rw [mellin_comp_mul_left _ _ Real.pi_pos, ← gamma_mul_spectralEta_eq_mellin lam hs hheat hsum,
    Complex.Gammaℝ_def, smul_eq_mul, neg_div, mul_assoc]

/-! ### Consequences of a spectral gap -/

/-- Comparison of negative powers above a positive lower bound. -/
private theorem rpow_neg_le_of_le {c x σ r : ℝ} (hc : 0 < c) (hx : c ≤ x) (hσr : σ ≤ r) :
    x ^ (-r) ≤ c ^ (σ - r) * x ^ (-σ) := by
  have hx0 : 0 < x := hc.trans_le hx
  calc x ^ (-r) = x ^ (σ - r) * x ^ (-σ) := by
        rw [← Real.rpow_add hx0]; ring_nf
    _ ≤ c ^ (σ - r) * x ^ (-σ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hc hx (by linarith))
          (by positivity)

private theorem summable_weight_of_gap (lam : ι → ℝ) {c σ r : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (hσ : Summable fun i => |lam i| ^ (-σ))
    (hr : σ ≤ r) :
    Summable fun i => ‖(lam i : ℂ)‖ / (lam i ^ 2) ^ ((r + 1) / 2) := by
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (hσ.mul_left (c ^ (σ - r)))
  rcases hgap i with h | h
  · rw [h]
    simp only [Complex.ofReal_zero, norm_zero, zero_div]
    positivity
  · have hne : lam i ≠ 0 := abs_pos.mp (hc.trans_le h)
    rw [norm_div_rpow_eq hne]
    exact rpow_neg_le_of_le hc h hr

/-- A Gaussian bound for one heat term above the gap. -/
private theorem norm_heat_term_le {c σ t x : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hx : x = 0 ∨ c ≤ |x|) (n : ℕ) (hn : σ + 1 ≤ 2 * n) :
    ‖(x : ℂ) * ((Real.exp (-(x ^ 2) * t) : ℝ) : ℂ)‖ ≤
      (n.factorial / t ^ n * c ^ (σ - (2 * n - 1))) * |x| ^ (-σ) := by
  rcases hx with h | h
  · rw [h]
    simp only [Complex.ofReal_zero, zero_mul, norm_zero]
    positivity
  have ha : 0 < |x| := hc.trans_le h
  have hy : 0 < x ^ 2 * t := by
    have : 0 < x ^ 2 := by rw [← sq_abs]; positivity
    positivity
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.abs_exp]
  have key : Real.exp (-(x ^ 2) * t) ≤ n.factorial / (x ^ 2 * t) ^ n := by
    have h1 := Real.pow_div_factorial_le_exp (x ^ 2 * t) hy.le n
    rw [div_le_iff₀ (by positivity)] at h1
    rw [neg_mul, Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
    exact h1
  have hpow : |x| / (x ^ 2 * t) ^ n = (t ^ n)⁻¹ * |x| ^ (-((2 * n : ℝ) - 1)) := by
    rw [show -((2 * n : ℝ) - 1) = 1 - ((2 * n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_sub ha, Real.rpow_one, Real.rpow_natCast, mul_pow, ← sq_abs, ← pow_mul]
    field_simp
  calc |x| * Real.exp (-(x ^ 2) * t) ≤ |x| * (n.factorial / (x ^ 2 * t) ^ n) :=
        mul_le_mul_of_nonneg_left key ha.le
    _ = n.factorial / t ^ n * |x| ^ (-((2 * n : ℝ) - 1)) := by
        rw [mul_div_assoc', mul_comm, mul_div_assoc, hpow]; ring
    _ ≤ n.factorial / t ^ n * (c ^ (σ - (2 * n - 1)) * |x| ^ (-σ)) :=
        mul_le_mul_of_nonneg_left (rpow_neg_le_of_le hc h (by linarith)) (by positivity)
    _ = _ := by ring

/-- Above a spectral gap, polynomial growth `∑ |λ|^{-σ} < ∞` makes the heat series absolutely
convergent for every `t > 0`. -/
theorem summable_norm_heat_of_gap (lam : ι → ℝ) {c σ : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (hσ : Summable fun i => |lam i| ^ (-σ))
    {t : ℝ} (ht : 0 < t) :
    Summable fun i => ‖(lam i : ℂ) * ((Real.exp (-(lam i ^ 2) * t) : ℝ) : ℂ)‖ := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((σ + 1) / 2)
  exact Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    (fun i => norm_heat_term_le hc ht (hgap i) n (by linarith)) (hσ.mul_left _)

/-- Large-time exponential decay of the signed heat trace from a spectral gap. -/
theorem signedHeatTrace_isBigO_atTop (lam : ι → ℝ) {c σ : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (hσ : Summable fun i => |lam i| ^ (-σ)) :
    signedHeatTrace lam =O[atTop] fun t => Real.exp (-(c ^ 2) * t) := by
  have hS := summable_norm_heat_of_gap lam hc hgap hσ one_pos
  set S := ∑' i, ‖(lam i : ℂ) * ((Real.exp (-(lam i ^ 2) * 1) : ℝ) : ℂ)‖
  refine IsBigO.of_bound (Real.exp (c ^ 2) * S) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [Real.norm_eq_abs, Real.abs_exp]
  have hterm : ∀ i, ‖(lam i : ℂ) * ((Real.exp (-(lam i ^ 2) * t) : ℝ) : ℂ)‖ ≤
      Real.exp (c ^ 2) * Real.exp (-(c ^ 2) * t) *
        ‖(lam i : ℂ) * ((Real.exp (-(lam i ^ 2) * 1) : ℝ) : ℂ)‖ := by
    intro i
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    rcases hgap i with h | h
    · rw [h]; simp only [abs_zero, zero_mul, mul_zero, le_refl]
    rw [show Real.exp (c ^ 2) * Real.exp (-(c ^ 2) * t) * (|lam i| * Real.exp (-lam i ^ 2 * 1)) =
        |lam i| * Real.exp (c ^ 2 + -(c ^ 2) * t + -lam i ^ 2 * 1) by
          rw [Real.exp_add, Real.exp_add]; ring]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have h2 : c ^ 2 ≤ lam i ^ 2 := by
      rw [← sq_abs (lam i)]; exact pow_le_pow_left₀ hc.le h 2
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr ht)]
  calc ‖signedHeatTrace lam t‖ ≤ Real.exp (c ^ 2) * Real.exp (-(c ^ 2) * t) * S :=
        tsum_of_norm_bounded (hS.hasSum.mul_left _) hterm
    _ = Real.exp (c ^ 2) * S * Real.exp (-(c ^ 2) * t) := by ring

/-- The signed heat trace is continuous on `(0, ∞)` (uniform convergence on `[t₀, ∞)`). -/
theorem continuousOn_signedHeatTrace (lam : ι → ℝ) {c σ : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (hσ : Summable fun i => |lam i| ^ (-σ)) :
    ContinuousOn (signedHeatTrace lam) (Ioi 0) := by
  intro t₀ ht₀
  have ht₀' : (0 : ℝ) < t₀ := ht₀
  have hcont : ContinuousOn (signedHeatTrace lam) (Ioi (t₀ / 2)) := by
    refine continuousOn_tsum (fun i => Continuous.continuousOn (by fun_prop))
      (summable_norm_heat_of_gap lam hc hgap hσ (half_pos ht₀')) (fun i t ht => ?_)
    have ht : t₀ / 2 < t := ht
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    nlinarith [sq_nonneg (lam i)]
  exact (hcont.continuousAt (Ioi_mem_nhds (half_lt_self ht₀'))).continuousWithinAt

private theorem locallyIntegrableOn_signedHeatTrace (lam : ι → ℝ) {c σ : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (hσ : Summable fun i => |lam i| ^ (-σ)) :
    LocallyIntegrableOn (signedHeatTrace lam) (Ioi 0) :=
  (continuousOn_signedHeatTrace lam hc hgap hσ).locallyIntegrableOn measurableSet_Ioi

/-! ### The continued eta function and its value at zero -/

/-- The eta function defined through the Mellin transform of the signed heat trace,
`η(s) = Γ((s+1)/2)⁻¹ ∫₀^∞ t^{(s-1)/2} Tr (D e^{-tD²}) dt`. It is the analytic continuation of
`spectralEta` (see `spectralEtaMellin_eq_spectralEta`, `differentiableAt_spectralEtaMellin`). -/
noncomputable def spectralEtaMellin (lam : ι → ℝ) (s : ℂ) : ℂ :=
  mellin (signedHeatTrace lam) ((s + 1) / 2) / Complex.Gamma ((s + 1) / 2)

/-- The (unreduced) eta invariant: the value at `s = 0` of the continued eta function. -/
noncomputable def spectralEtaZero (lam : ι → ℝ) : ℂ :=
  spectralEtaMellin lam 0

/-- In the convergence region the continued eta function is the Dirichlet series. -/
theorem spectralEtaMellin_eq_spectralEta [Countable ι] (lam : ι → ℝ) {c σ : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (hσ : Summable fun i => |lam i| ^ (-σ))
    {s : ℂ} (hs : -1 < s.re) (hσs : σ ≤ s.re) :
    spectralEtaMellin lam s = spectralEta lam s := by
  have hΓ : Complex.Gamma ((s + 1) / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
    linarith
  rw [spectralEtaMellin, ← gamma_mul_spectralEta_eq_mellin_aux lam hs
    (fun t ht => (summable_norm_heat_of_gap lam hc hgap hσ ht).of_norm)
    (summable_weight_of_gap lam hc hgap hσ hσs)]
  field_simp

/-- **Analytic continuation.** With a spectral gap, polynomial growth, and a small-time bound
`Tr (D e^{-tD²}) = O(t^{-b})`, the continued eta function is holomorphic on `re s > 2b - 1`. -/
theorem differentiableAt_spectralEtaMellin (lam : ι → ℝ) {c σ b : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (hσ : Summable fun i => |lam i| ^ (-σ))
    (hb : signedHeatTrace lam =O[𝓝[>] 0] (· ^ (-b))) {s : ℂ} (hs : 2 * b - 1 < s.re) :
    DifferentiableAt ℂ (spectralEtaMellin lam) s := by
  have hm : DifferentiableAt ℂ (mellin (signedHeatTrace lam)) ((s + 1) / 2) :=
    mellin_differentiableAt_of_isBigO_rpow_exp (a := c ^ 2) (by positivity)
      (locallyIntegrableOn_signedHeatTrace lam hc hgap hσ)
      (signedHeatTrace_isBigO_atTop lam hc hgap hσ) hb
      (by rw [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]; linarith)
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (z + 1) / 2) s := by fun_prop
  have h2 := (hm.comp s h1).mul ((Complex.differentiable_one_div_Gamma ((s + 1) / 2)).comp s h1)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp [spectralEtaMellin, div_eq_mul_inv]

/-- The continued eta function is holomorphic near `s = 0` when `b < 1/2`. -/
theorem differentiableAt_spectralEtaMellin_zero (lam : ι → ℝ) {c σ b : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (hσ : Summable fun i => |lam i| ^ (-σ))
    (hb : signedHeatTrace lam =O[𝓝[>] 0] (· ^ (-b))) (hb' : b < 1 / 2) :
    DifferentiableAt ℂ (spectralEtaMellin lam) 0 :=
  differentiableAt_spectralEtaMellin lam hc hgap hσ hb (by rw [Complex.zero_re]; linarith)

private theorem cpow_half_sub_one {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ ((1 : ℂ) / 2 - 1) = ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow ht.le]
  congr 1
  push_cast
  ring

/-- The eta invariant as an integral: `η(0) = π^{-1/2} ∫₀^∞ t^{-1/2} Tr (D e^{-tD²}) dt`. -/
theorem spectralEtaZero_eq_integral (lam : ι → ℝ) :
    spectralEtaZero lam = ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in Ioi (0 : ℝ), ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * signedHeatTrace lam t := by
  have hΓ : Complex.Gamma (1 / 2) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    ring_nf
  rw [spectralEtaZero, spectralEtaMellin, zero_add, hΓ, mellin, div_eq_inv_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  rw [smul_eq_mul, cpow_half_sub_one ht]

/-- The integral defining `spectralEtaZero` converges absolutely. -/
theorem integrableOn_spectralEtaZero_integrand (lam : ι → ℝ) {c σ b : ℝ} (hc : 0 < c)
    (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (hσ : Summable fun i => |lam i| ^ (-σ))
    (hb : signedHeatTrace lam =O[𝓝[>] 0] (· ^ (-b))) (hb' : b < 1 / 2) :
    IntegrableOn (fun t : ℝ => ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * signedHeatTrace lam t)
      (Ioi 0) := by
  have h : MellinConvergent (signedHeatTrace lam) (1 / 2) :=
    mellinConvergent_of_isBigO_rpow_exp (a := c ^ 2) (by positivity)
      (locallyIntegrableOn_signedHeatTrace lam hc hgap hσ)
      (signedHeatTrace_isBigO_atTop lam hc hgap hσ) hb (by norm_num; linarith)
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  dsimp only
  rw [smul_eq_mul, cpow_half_sub_one ht]

/-- **Uniqueness of the continuation.** Any function holomorphic on the half-plane
`re s > 2b - 1` that agrees with the eta Dirichlet series for `re s` large takes the value
`spectralEtaZero` at `s = 0`. -/
theorem eq_spectralEtaZero_of_differentiableOn [Countable ι] (lam : ι → ℝ) {c σ b R : ℝ}
    (hc : 0 < c) (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|) (hσ : Summable fun i => |lam i| ^ (-σ))
    (hb : signedHeatTrace lam =O[𝓝[>] 0] (· ^ (-b))) (hb' : b < 1 / 2) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G {s | 2 * b - 1 < s.re})
    (hGeq : ∀ s : ℂ, R < s.re → G s = spectralEta lam s) :
    G 0 = spectralEtaZero lam := by
  set U : Set ℂ := {s | 2 * b - 1 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hF : DifferentiableOn ℂ (spectralEtaMellin lam) U := fun s hs =>
    (differentiableAt_spectralEtaMellin lam hc hgap hσ hb hs).differentiableWithinAt
  set M : ℝ := max (max R σ) (max (2 * b - 1) (-1))
  have hV : IsOpen {s : ℂ | M < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hz : ((M + 1 : ℝ) : ℂ) ∈ {s : ℂ | M < s.re} := by
    simp only [mem_ofPred_eq, Complex.ofReal_re]; linarith
  have hzU : ((M + 1 : ℝ) : ℂ) ∈ U := by
    simp only [U, mem_ofPred_eq, Complex.ofReal_re]
    have : 2 * b - 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hev : G =ᶠ[𝓝 ((M + 1 : ℝ) : ℂ)] spectralEtaMellin lam := by
    filter_upwards [hV.mem_nhds hz] with s hs
    have hs' : M < s.re := hs
    have hR : R ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hσM : σ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have h1 : -1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [hGeq s (by linarith), spectralEtaMellin_eq_spectralEta lam hc hgap hσ (by linarith)
      (by linarith)]
  have h0 : (0 : ℂ) ∈ U := by
    simp only [U, mem_ofPred_eq, Complex.zero_re]; linarith
  exact (hG.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hF.analyticOnNhd hU)
    (convex_halfSpace_re_gt _).isPreconnected hzU hev h0

/-! ### Calibrations: reindexing, orientation reversal, symmetric and finite spectra -/

private theorem mellin_congr_Ioi {f g : ℝ → ℂ} (h : EqOn f g (Ioi 0)) (s : ℂ) :
    mellin f s = mellin g s :=
  setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [h ht])

private theorem mellin_neg' (f : ℝ → ℂ) (s : ℂ) : mellin (fun t => -f t) s = -mellin f s := by
  simp only [mellin, smul_neg, integral_neg]

/-- Eta is invariant under relabelling the spectrum. -/
theorem spectralEta_comp_equiv {ι' : Type*} (lam : ι → ℝ) (e : ι' ≃ ι) (s : ℂ) :
    spectralEta (lam ∘ e) s = spectralEta lam s :=
  e.tsum_eq (fun i => (SignType.sign (lam i) : ℂ) / ((|lam i| : ℝ) : ℂ) ^ s)

theorem signedHeatTrace_comp_equiv {ι' : Type*} (lam : ι → ℝ) (e : ι' ≃ ι) :
    signedHeatTrace (lam ∘ e) = signedHeatTrace lam := by
  funext t
  exact e.tsum_eq (fun i => (lam i : ℂ) * ((Real.exp (-(lam i ^ 2) * t) : ℝ) : ℂ))

theorem spectralEtaMellin_comp_equiv {ι' : Type*} (lam : ι → ℝ) (e : ι' ≃ ι) :
    spectralEtaMellin (lam ∘ e) = spectralEtaMellin lam := by
  funext s
  rw [spectralEtaMellin, spectralEtaMellin, signedHeatTrace_comp_equiv]

theorem spectralEtaZero_comp_equiv {ι' : Type*} (lam : ι → ℝ) (e : ι' ≃ ι) :
    spectralEtaZero (lam ∘ e) = spectralEtaZero lam := by
  rw [spectralEtaZero, spectralEtaZero, spectralEtaMellin_comp_equiv]

/-- Orientation reversal: eta of `-λ` is minus eta. -/
theorem spectralEta_neg (lam : ι → ℝ) (s : ℂ) : spectralEta (-lam) s = -spectralEta lam s := by
  rw [spectralEta, spectralEta, ← tsum_neg]
  congr 1
  ext i
  rw [Pi.neg_apply, Left.sign_neg, SignType.coe_neg, abs_neg, neg_div]

theorem signedHeatTrace_neg (lam : ι → ℝ) (t : ℝ) :
    signedHeatTrace (-lam) t = -signedHeatTrace lam t := by
  rw [signedHeatTrace, signedHeatTrace, ← tsum_neg]
  congr 1
  ext i
  simp

theorem spectralEtaMellin_neg (lam : ι → ℝ) (s : ℂ) :
    spectralEtaMellin (-lam) s = -spectralEtaMellin lam s := by
  have h : signedHeatTrace (-lam) = fun t => -signedHeatTrace lam t :=
    funext (signedHeatTrace_neg lam)
  rw [spectralEtaMellin, spectralEtaMellin, h, mellin_neg', neg_div]

theorem spectralEtaZero_neg (lam : ι → ℝ) : spectralEtaZero (-lam) = -spectralEtaZero lam :=
  spectralEtaMellin_neg lam 0

/-- A spectrum symmetric under `λ ↦ -λ` (via a relabelling `e`) has vanishing eta series. -/
theorem spectralEta_eq_zero_of_symm (lam : ι → ℝ) (e : ι ≃ ι) (he : ∀ i, lam (e i) = -lam i)
    (s : ℂ) : spectralEta lam s = 0 := by
  have h : lam ∘ e = -lam := funext he
  have h2 := spectralEta_comp_equiv lam e s
  rw [h, spectralEta_neg] at h2
  exact CharZero.eq_neg_self_iff.mp h2.symm

theorem spectralEtaMellin_eq_zero_of_symm (lam : ι → ℝ) (e : ι ≃ ι)
    (he : ∀ i, lam (e i) = -lam i) (s : ℂ) : spectralEtaMellin lam s = 0 := by
  have h : lam ∘ e = -lam := funext he
  have h2 := congrFun (spectralEtaMellin_comp_equiv lam e) s
  rw [h, spectralEtaMellin_neg] at h2
  exact CharZero.eq_neg_self_iff.mp h2.symm

/-- A symmetric spectrum has eta invariant zero. -/
theorem spectralEtaZero_eq_zero_of_symm (lam : ι → ℝ) (e : ι ≃ ι)
    (he : ∀ i, lam (e i) = -lam i) : spectralEtaZero lam = 0 :=
  spectralEtaMellin_eq_zero_of_symm lam e he 0

/-- For a finite spectrum the continued eta function is the (finite) Dirichlet sum. -/
theorem spectralEtaMellin_eq_spectralEta_of_finite [Finite ι] (lam : ι → ℝ) {s : ℂ}
    (hs : -1 < s.re) : spectralEtaMellin lam s = spectralEta lam s := by
  have hΓ : Complex.Gamma ((s + 1) / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
    linarith
  rw [spectralEtaMellin, ← gamma_mul_spectralEta_eq_mellin lam hs (fun _ _ => .of_finite)
    .of_finite]
  field_simp

private theorem sign_cast_eq (x : ℝ) :
    (SignType.sign x : ℂ) = (if 0 < x then 1 else 0) - (if x < 0 then 1 else 0) := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [h, sign_neg h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, sign_pos h, not_lt.mpr h.le]

/-- **Finite spectrum calibration**: `η(0) = #{λ > 0} - #{λ < 0}`. -/
theorem spectralEtaZero_of_fintype [Fintype ι] (lam : ι → ℝ) :
    spectralEtaZero lam =
      ((Finset.univ.filter fun i => 0 < lam i).card : ℂ) -
        ((Finset.univ.filter fun i => lam i < 0).card : ℂ) := by
  rw [spectralEtaZero, spectralEtaMellin_eq_spectralEta_of_finite lam (by simp), spectralEta,
    tsum_fintype]
  simp only [Complex.cpow_zero, div_one, sign_cast_eq, Finset.sum_sub_distrib, Finset.sum_boole]

/-! ### Kernel dimension and reduced eta -/

/-- The multiplicity of the eigenvalue `0` (`0` if it is infinite). -/
noncomputable def spectralKernelDim (lam : ι → ℝ) : ℕ :=
  Nat.card {i // lam i = 0}

/-- The reduced eta invariant `η̄ = (η + h) / 2`, where `h` is the kernel dimension. -/
noncomputable def reducedSpectralEtaZero (lam : ι → ℝ) : ℂ :=
  (spectralEtaZero lam + spectralKernelDim lam) / 2

theorem spectralEtaZero_eq_two_mul_reduced_sub (lam : ι → ℝ) :
    spectralEtaZero lam = 2 * reducedSpectralEtaZero lam - spectralKernelDim lam := by
  rw [reducedSpectralEtaZero]; ring

theorem spectralKernelDim_neg (lam : ι → ℝ) : spectralKernelDim (-lam) = spectralKernelDim lam :=
  Nat.card_congr (Equiv.subtypeEquivRight fun i => by simp)

/-- Orientation reversal for reduced eta: `η̄(-λ) = -η̄(λ) + h`. -/
theorem reducedSpectralEtaZero_neg (lam : ι → ℝ) :
    reducedSpectralEtaZero (-lam) = -reducedSpectralEtaZero lam + spectralKernelDim lam := by
  rw [reducedSpectralEtaZero, reducedSpectralEtaZero, spectralEtaZero_neg, spectralKernelDim_neg]
  ring

theorem reducedSpectralEtaZero_of_symm (lam : ι → ℝ) (e : ι ≃ ι)
    (he : ∀ i, lam (e i) = -lam i) :
    reducedSpectralEtaZero lam = (spectralKernelDim lam : ℂ) / 2 := by
  rw [reducedSpectralEtaZero, spectralEtaZero_eq_zero_of_symm lam e he, zero_add]

theorem spectralKernelDim_of_fintype [Fintype ι] (lam : ι → ℝ) :
    spectralKernelDim lam = (Finset.univ.filter fun i => lam i = 0).card := by
  rw [spectralKernelDim, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Finite spectrum: `η̄(0) = (#{λ > 0} - #{λ < 0} + #{λ = 0}) / 2`. -/
theorem reducedSpectralEtaZero_of_fintype [Fintype ι] (lam : ι → ℝ) :
    reducedSpectralEtaZero lam =
      (((Finset.univ.filter fun i => 0 < lam i).card : ℂ) -
        ((Finset.univ.filter fun i => lam i < 0).card : ℂ) +
          ((Finset.univ.filter fun i => lam i = 0).card : ℂ)) / 2 := by
  rw [reducedSpectralEtaZero, spectralEtaZero_of_fintype, spectralKernelDim_of_fintype]

/-! ### Additivity over disjoint unions of spectra -/

theorem signedHeatTrace_sumElim {ι' : Type*} (lam : ι → ℝ) (lam' : ι' → ℝ) {t : ℝ}
    (h : Summable fun i => (lam i : ℂ) * ((Real.exp (-(lam i ^ 2) * t) : ℝ) : ℂ))
    (h' : Summable fun i => (lam' i : ℂ) * ((Real.exp (-(lam' i ^ 2) * t) : ℝ) : ℂ)) :
    signedHeatTrace (Sum.elim lam lam') t = signedHeatTrace lam t + signedHeatTrace lam' t := by
  unfold signedHeatTrace
  rw [Summable.tsum_sum]
  · simp only [Sum.elim_inl, Sum.elim_inr]
  · simpa only [Function.comp_def, Sum.elim_inl] using h
  · simpa only [Function.comp_def, Sum.elim_inr] using h'

theorem spectralEtaMellin_sumElim {ι' : Type*} (lam : ι → ℝ) (lam' : ι' → ℝ)
    {c c' σ σ' b b' : ℝ} (hc : 0 < c) (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|)
    (hσ : Summable fun i => |lam i| ^ (-σ)) (hb : signedHeatTrace lam =O[𝓝[>] 0] (· ^ (-b)))
    (hc' : 0 < c') (hgap' : ∀ i, lam' i = 0 ∨ c' ≤ |lam' i|)
    (hσ' : Summable fun i => |lam' i| ^ (-σ'))
    (hb' : signedHeatTrace lam' =O[𝓝[>] 0] (· ^ (-b'))) {s : ℂ}
    (hs : 2 * b - 1 < s.re) (hs' : 2 * b' - 1 < s.re) :
    spectralEtaMellin (Sum.elim lam lam') s = spectralEtaMellin lam s + spectralEtaMellin lam' s := by
  have hre : ((s + 1) / 2).re = (s.re + 1) / 2 := by
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
  have hm : MellinConvergent (signedHeatTrace lam) ((s + 1) / 2) :=
    mellinConvergent_of_isBigO_rpow_exp (a := c ^ 2) (by positivity)
      (locallyIntegrableOn_signedHeatTrace lam hc hgap hσ)
      (signedHeatTrace_isBigO_atTop lam hc hgap hσ) hb (by rw [hre]; linarith)
  have hm' : MellinConvergent (signedHeatTrace lam') ((s + 1) / 2) :=
    mellinConvergent_of_isBigO_rpow_exp (a := c' ^ 2) (by positivity)
      (locallyIntegrableOn_signedHeatTrace lam' hc' hgap' hσ')
      (signedHeatTrace_isBigO_atTop lam' hc' hgap' hσ') hb' (by rw [hre]; linarith)
  have hEq : EqOn (signedHeatTrace (Sum.elim lam lam'))
      (fun t => signedHeatTrace lam t + signedHeatTrace lam' t) (Ioi 0) := fun t ht =>
    signedHeatTrace_sumElim lam lam' (summable_norm_heat_of_gap lam hc hgap hσ ht).of_norm
      (summable_norm_heat_of_gap lam' hc' hgap' hσ' ht).of_norm
  rw [spectralEtaMellin, spectralEtaMellin, spectralEtaMellin, mellin_congr_Ioi hEq,
    (hasMellin_add hm hm').2, add_div]

theorem spectralEtaZero_sumElim {ι' : Type*} (lam : ι → ℝ) (lam' : ι' → ℝ)
    {c c' σ σ' b b' : ℝ} (hc : 0 < c) (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|)
    (hσ : Summable fun i => |lam i| ^ (-σ)) (hb : signedHeatTrace lam =O[𝓝[>] 0] (· ^ (-b)))
    (hb1 : b < 1 / 2)
    (hc' : 0 < c') (hgap' : ∀ i, lam' i = 0 ∨ c' ≤ |lam' i|)
    (hσ' : Summable fun i => |lam' i| ^ (-σ'))
    (hb' : signedHeatTrace lam' =O[𝓝[>] 0] (· ^ (-b'))) (hb1' : b' < 1 / 2) :
    spectralEtaZero (Sum.elim lam lam') = spectralEtaZero lam + spectralEtaZero lam' :=
  spectralEtaMellin_sumElim lam lam' hc hgap hσ hb hc' hgap' hσ' hb'
    (by rw [Complex.zero_re]; linarith) (by rw [Complex.zero_re]; linarith)

theorem spectralKernelDim_sumElim {ι' : Type*} (lam : ι → ℝ) (lam' : ι' → ℝ)
    [Finite {i // lam i = 0}] [Finite {i // lam' i = 0}] :
    spectralKernelDim (Sum.elim lam lam') = spectralKernelDim lam + spectralKernelDim lam' := by
  have e : {x // Sum.elim lam lam' x = 0} ≃ {i // lam i = 0} ⊕ {i // lam' i = 0} :=
    Equiv.subtypeSum
  rw [spectralKernelDim, Nat.card_congr e, Nat.card_sum]
  rfl

theorem reducedSpectralEtaZero_sumElim {ι' : Type*} (lam : ι → ℝ) (lam' : ι' → ℝ)
    [Finite {i // lam i = 0}] [Finite {i // lam' i = 0}]
    {c c' σ σ' b b' : ℝ} (hc : 0 < c) (hgap : ∀ i, lam i = 0 ∨ c ≤ |lam i|)
    (hσ : Summable fun i => |lam i| ^ (-σ)) (hb : signedHeatTrace lam =O[𝓝[>] 0] (· ^ (-b)))
    (hb1 : b < 1 / 2)
    (hc' : 0 < c') (hgap' : ∀ i, lam' i = 0 ∨ c' ≤ |lam' i|)
    (hσ' : Summable fun i => |lam' i| ^ (-σ'))
    (hb' : signedHeatTrace lam' =O[𝓝[>] 0] (· ^ (-b'))) (hb1' : b' < 1 / 2) :
    reducedSpectralEtaZero (Sum.elim lam lam') =
      reducedSpectralEtaZero lam + reducedSpectralEtaZero lam' := by
  rw [reducedSpectralEtaZero, reducedSpectralEtaZero, reducedSpectralEtaZero,
    spectralEtaZero_sumElim lam lam' hc hgap hσ hb hb1 hc' hgap' hσ' hb' hb1',
    spectralKernelDim_sumElim]
  push_cast
  ring

private theorem cpow_sub_one_eq {t : ℝ} (ht : 0 < t) (w : ℝ) :
    (t : ℂ) ^ ((w : ℂ) - 1) = ((t ^ (w - 1) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow ht.le]
  push_cast
  rfl

/-! ### The odd Hurwitz zeta function at `s = 0` -/

/-- The odd Hurwitz zeta function at `0` as half the Mellin integral of the odd kernel. -/
theorem hurwitzZetaOdd_zero_eq_integral (a : ℝ) :
    hurwitzZetaOdd a 0 =
      ((∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * oddKernel a t : ℝ) : ℂ) / 2 := by
  rw [hurwitzZetaOdd, completedHurwitzZetaOdd, (isStrong_hurwitzOddFEPair a).Λ_eq, zero_add,
    Complex.Gammaℝ_one, div_one, mellin, ← integral_complex_ofReal]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have h := cpow_sub_one_eq ht (1 / 2)
  rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring, show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring]
    at h
  simp only [hurwitzOddFEPair_f, Function.comp_apply, smul_eq_mul]
  rw [h, Complex.ofReal_mul]

theorem gammaℝ_neg_one : Complex.Gammaℝ (-1) = -2 * Real.pi := by
  have hΓ : Complex.Gamma (-1 / 2) = -2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    have h := Complex.Gamma_add_one (-1 / 2) (by norm_num)
    rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring, Complex.Gamma_one_half_eq] at h
    linear_combination 2 * h
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Complex.Gammaℝ_def, show -(-1 : ℂ) / 2 = 1 / 2 by ring, show (-1 : ℂ) / 2 = -1 / 2 by ring,
    hΓ, mul_left_comm, ← Complex.cpow_add _ _ hπ, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring,
    Complex.cpow_one]

private theorem bernoulli_two_eval (x : ℂ) :
    ((Polynomial.bernoulli 2).map (algebraMap ℚ ℂ)).eval x = x ^ 2 - x + 1 / 6 := by
  simp [Polynomial.bernoulli_def, Finset.sum_range_succ, bernoulli_two]
  ring

private theorem coe_ne_zero_of_mem_Ioo {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : (a : UnitAddCircle) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  rw [zsmul_one] at hn
  have h0 : (0 : ℝ) < n := hn ▸ ha.1
  have h1 : (n : ℝ) < 1 := hn ▸ ha.2
  have h0' : 0 < n := by exact_mod_cast h0
  have h1' : n < 1 := by exact_mod_cast h1
  omega

theorem completedHurwitzZetaEven_neg_one {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    completedHurwitzZetaEven a (-1) = Real.pi * (a ^ 2 - a + 1 / 6) := by
  have h1 := hurwitzZetaEven_def_of_ne_or_ne (s := -1) (Or.inl (coe_ne_zero_of_mem_Ioo ha))
  have h2 := hurwitzZetaEven_one_sub_two_mul_nat (k := 1) one_ne_zero (Ioo_subset_Icc_self ha)
  rw [show (1 : ℂ) - 2 * ((1 : ℕ) : ℂ) = -1 by norm_num, bernoulli_two_eval, h1,
    gammaℝ_neg_one] at h2
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp at h2
  push_cast at h2
  linear_combination -h2 / 6

/-- The truncated even-kernel integrand appearing in `Λ₀` at `s = -1/2`. -/
private noncomputable def evenIntegrand (a t : ℝ) : ℝ :=
  t ^ (-(3 / 2 : ℝ)) * (evenKernel a t - (Ioo 0 1).indicator (fun x => x ^ (-(1 / 2 : ℝ))) t)

private theorem mellin_integrand_ae_eq {a : ℝ} (ha : (a : UnitAddCircle) ≠ 0) :
    (fun t : ℝ => (t : ℂ) ^ ((-1 / 2 : ℂ) - 1) • (hurwitzEvenFEPair a).f_modif t)
      =ᵐ[volume.restrict (Ioi 0)] fun t => ((evenIntegrand a t : ℝ) : ℂ) := by
  refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
  filter_upwards [compl_mem_ae_iff.mpr (Subsingleton.measure_zero (s := {1}) (by simp) _)]
    with t (ht₁ : t ≠ 1) (ht₀ : 0 < t)
  have h := cpow_sub_one_eq ht₀ (-1 / 2)
  rw [show ((-1 / 2 : ℝ) : ℂ) = -1 / 2 by push_cast; ring,
    show (-1 / 2 : ℝ) - 1 = -(3 / 2) by ring] at h
  rw [h, smul_eq_mul, evenIntegrand, Complex.ofReal_mul]
  congr 1
  simp only [WeakFEPair.f_modif, hurwitzEvenFEPair, ha, ↓reduceIte, Pi.add_apply, Function.comp_apply]
  rcases lt_or_gt_of_ne ht₁ with h1 | h1
  · rw [indicator_of_notMem (by simp [h1.le]), indicator_of_mem (by simp [ht₀, h1]),
      indicator_of_mem (by simp [ht₀, h1])]
    push_cast; ring
  · rw [indicator_of_mem (by simpa using h1), indicator_of_notMem (by simp [h1.le]),
      indicator_of_notMem (by simp [h1.le])]
    push_cast; ring

private theorem Λ₀_neg_half_eq_integral {a : ℝ} (ha : (a : UnitAddCircle) ≠ 0) :
    (hurwitzEvenFEPair a).Λ₀ (-1 / 2) = ((∫ t in Ioi (0 : ℝ), evenIntegrand a t : ℝ) : ℂ) := by
  rw [WeakFEPair.Λ₀, mellin, ← integral_complex_ofReal]
  exact integral_congr_ae (mellin_integrand_ae_eq ha)

/-- Closed form of the truncated even-kernel integral. -/
private theorem integral_evenIntegrand {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∫ t in Ioi (0 : ℝ), evenIntegrand a t = 1 + 2 * Real.pi * (a ^ 2 - a + 1 / 6) := by
  have h := completedHurwitzZetaEven_eq a (-1)
  have hne := coe_ne_zero_of_mem_Ioo ha
  rw [completedHurwitzZetaEven₀, completedHurwitzZetaEven_neg_one ha,
    show (-1 : ℂ) / 2 = -1 / 2 by ring, Λ₀_neg_half_eq_integral hne] at h
  simp only [hne, ↓reduceIte] at h
  apply Complex.ofReal_injective
  push_cast
  linear_combination -2 * h

/-- The `a`-derivative of the even Hurwitz kernel is `-2πt` times the odd kernel. -/
theorem hasDerivAt_evenKernel (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun b : ℝ => evenKernel b t) (-2 * Real.pi * t * oddKernel a t) a := by
  have hτ : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
  have h1 : HasDerivAt (fun z : ℂ => z * Complex.I * t) (1 * Complex.I * t) (a : ℂ) :=
    ((hasDerivAt_id (a : ℂ)).mul_const Complex.I).mul_const (t : ℂ)
  have h2 := (hasDerivAt_jacobiTheta₂_fst ((a : ℂ) * Complex.I * t) hτ).comp (a : ℂ) h1
  have h3 : HasDerivAt (fun z : ℂ => -(Real.pi : ℂ) * z ^ 2 * t)
      (-(Real.pi : ℂ) * (2 * (a : ℂ) ^ 1 * 1) * t) (a : ℂ) :=
    (((hasDerivAt_id (a : ℂ)).pow 2).const_mul _).mul_const _
  have h4 := (h3.cexp.mul h2).real_of_complex
  convert h4 using 1
  · funext b
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [← evenKernel_def b t, Complex.ofReal_re]
  · have h5 := oddKernel_def' a t
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [← Complex.ofReal_re (-2 * Real.pi * t * oddKernel a t)]
    congr 1
    push_cast
    rw [h5]
    simp only [Function.comp_apply]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

/-- Gaussian bound used for the dual (sine) series. -/
private noncomputable def sinBound : ℝ := ∑' n : ℕ, 2 * (n : ℝ) * Real.exp (-Real.pi * n ^ 2)

private theorem summable_sinBound_terms :
    Summable fun n : ℕ => 2 * (n : ℝ) * Real.exp (-Real.pi * n ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((Real.summable_pow_mul_exp_neg_nat_mul 1 Real.pi_pos).mul_left 2)
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have h2 : Real.exp (-Real.pi * n ^ 2) ≤ Real.exp (-Real.pi * n) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  rw [pow_one]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * n)).trans_eq (by ring)

private theorem sq_mul_exp_le (x : ℝ) (hx : 0 ≤ x) :
    (x + 1) ^ 2 * Real.exp (-(Real.pi * x)) ≤ 6 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp x ≤ Real.exp (Real.pi * x) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.two_le_pi])
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith

/-- Small-time bound for the odd kernel, uniform in `a`, from the functional equation. -/
private theorem rpow_mul_abs_oddKernel_le (a : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t ^ (-(1 / 2 : ℝ)) * |oddKernel a t| ≤ 6 * sinBound := by
  set u := 1 / t with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ ht0]; linarith
  have hu0 : 0 < u := by positivity
  have hS : |sinKernel a u| ≤ Real.exp (-(Real.pi * (u - 1))) * sinBound := by
    rw [← Real.norm_eq_abs]
    refine (hasSum_nat_sinKernel a hu0).norm_le_of_bounded
      (summable_sinBound_terms.hasSum.mul_left (Real.exp (-(Real.pi * (u - 1))))) (fun n => ?_)
    rcases Nat.eq_zero_or_pos n with h0 | h
    · subst h0; simp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp]
    have hs : |Real.sin (2 * Real.pi * a * n)| ≤ 1 := Real.abs_sin_le_one _
    have h2n : |2 * (n : ℝ)| = 2 * n := abs_of_nonneg (by positivity)
    rw [h2n]
    have he : Real.exp (-Real.pi * n ^ 2 * u) ≤
        Real.exp (-(Real.pi * (u - 1))) * Real.exp (-Real.pi * n ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : (1 : ℝ) ≤ n := by exact_mod_cast h
      have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left (sub_nonneg.mpr this)
        (sub_nonneg.mpr hu1)]
    calc 2 * (n : ℝ) * |Real.sin (2 * Real.pi * a * n)| * Real.exp (-Real.pi * n ^ 2 * u)
        ≤ 2 * n * 1 * (Real.exp (-(Real.pi * (u - 1))) * Real.exp (-Real.pi * n ^ 2)) := by
          gcongr
      _ = _ := by ring
  have hpow : t ^ (-(1 / 2 : ℝ)) * (1 / t ^ (3 / 2 : ℝ)) = u ^ 2 := by
    rw [hu, one_div (t ^ (3 / 2 : ℝ)), ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0,
      show -(1 / 2 : ℝ) + -(3 / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le,
      Real.rpow_natCast, one_div, inv_pow]
  have hB : 0 ≤ sinBound := tsum_nonneg (fun n => by positivity)
  rw [oddKernel_functional_equation, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤
    1 / t ^ (3 / 2 : ℝ)), ← mul_assoc, hpow]
  calc u ^ 2 * |sinKernel a u| ≤ u ^ 2 * (Real.exp (-(Real.pi * (u - 1))) * sinBound) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = ((u - 1) + 1) ^ 2 * Real.exp (-(Real.pi * (u - 1))) * sinBound := by ring
    _ ≤ 6 * sinBound := mul_le_mul_of_nonneg_right (sq_mul_exp_le _ (by linarith)) hB

/-- Gaussian bound for the direct series, uniform for `a ∈ [0, 1]`. -/
private noncomputable def oddBound : ℝ :=
  Real.exp (2 * Real.pi) * ∑' n : ℤ, (|(n : ℝ)| + 1) * Real.exp (-(Real.pi * |(n : ℝ)|))

private theorem summable_oddBound_terms :
    Summable fun n : ℤ => (|(n : ℝ)| + 1) * Real.exp (-(Real.pi * |(n : ℝ)|)) := by
  have hn : Summable fun n : ℕ => ((n : ℝ) + 1) * Real.exp (-(Real.pi * n)) := by
    have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 Real.pi_pos
    have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 Real.pi_pos
    refine (h1.add h0).congr (fun n => ?_)
    simp only [pow_one, pow_zero, one_mul, neg_mul]
    ring
  refine Summable.of_nat_of_neg ?_ ?_
  · refine hn.congr (fun n => ?_)
    simp
  · refine hn.congr (fun n => ?_)
    simp

private theorem sq_ge_of_int (n : ℤ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    |(n : ℝ)| - 2 ≤ ((n : ℝ) + a) ^ 2 := by
  rcases le_or_gt 0 n with h | h
  · have h' : (0 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_nonneg h']
    nlinarith
  · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt h)
    rw [abs_of_neg (by linarith)]
    nlinarith

private theorem sq_ge_of_gap (n : ℤ) {a δ : ℝ} (hδ : 0 ≤ δ) (ha0 : δ ≤ a) (ha1 : a ≤ 1 - δ) :
    δ ^ 2 ≤ ((n : ℝ) + a) ^ 2 := by
  rcases le_or_gt 0 n with h | h
  · have h' : (0 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith
  · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt h)
    nlinarith

/-- Large-time bound for the odd kernel, uniform for `a ∈ [δ, 1 - δ]`. -/
private theorem abs_oddKernel_le_large {a δ t : ℝ} (hδ : 0 ≤ δ) (ha0 : δ ≤ a) (ha1 : a ≤ 1 - δ)
    (ht : 1 ≤ t) :
    |oddKernel a t| ≤ oddBound * Real.exp (-(Real.pi * δ ^ 2 * (t - 1))) := by
  rw [← Real.norm_eq_abs]
  have hsum := (summable_oddBound_terms.hasSum.mul_left
    (Real.exp (2 * Real.pi) * Real.exp (-(Real.pi * δ ^ 2 * (t - 1)))))
  refine ((hasSum_int_oddKernel a (by linarith)).norm_le_of_bounded hsum (fun n => ?_)).trans
    (le_of_eq ?_)
  · rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    have hδa : 0 ≤ a := hδ.trans ha0
    have ha1' : a ≤ 1 := by linarith
    have habs : |(n : ℝ) + a| ≤ |(n : ℝ)| + 1 := by
      calc |(n : ℝ) + a| ≤ |(n : ℝ)| + |a| := abs_add_le _ _
        _ ≤ |(n : ℝ)| + 1 := by rw [abs_of_nonneg hδa]; linarith
    have he : Real.exp (-Real.pi * ((n : ℝ) + a) ^ 2 * t) ≤
        Real.exp (2 * Real.pi) * Real.exp (-(Real.pi * δ ^ 2 * (t - 1))) *
          Real.exp (-(Real.pi * |(n : ℝ)|)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 := sq_ge_of_int n hδa ha1'
      have h2 := sq_ge_of_gap n hδ ha0 ha1
      have h3 : δ ^ 2 * (t - 1) ≤ ((n : ℝ) + a) ^ 2 * (t - 1) :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      nlinarith [Real.pi_pos]
    calc |(n : ℝ) + a| * Real.exp (-Real.pi * ((n : ℝ) + a) ^ 2 * t)
        ≤ (|(n : ℝ)| + 1) * (Real.exp (2 * Real.pi) * Real.exp (-(Real.pi * δ ^ 2 * (t - 1))) *
          Real.exp (-(Real.pi * |(n : ℝ)|))) := by gcongr
      _ = _ := by ring
  · rw [oddBound]; ring

private theorem oddBound_nonneg : 0 ≤ oddBound :=
  mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n => by positivity)

private theorem sinBound_nonneg : 0 ≤ sinBound := tsum_nonneg fun n => by positivity

private theorem aestronglyMeasurable_evenIntegrand (a : ℝ) :
    AEStronglyMeasurable (evenIntegrand a) (volume.restrict (Ioi 0)) := by
  have h1 : AEStronglyMeasurable (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (volume.restrict (Ioi 0)) :=
    (measurable_id.pow_const _).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (evenKernel a) (volume.restrict (Ioi 0)) :=
    (continuousOn_evenKernel a).aestronglyMeasurable measurableSet_Ioi
  have h3 : AEStronglyMeasurable ((Ioo 0 1).indicator fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
      (volume.restrict (Ioi 0)) :=
    ((measurable_id.pow_const _).indicator measurableSet_Ioo).aestronglyMeasurable
  exact h1.mul (h2.sub h3)

private theorem integrable_evenIntegrand {a : ℝ} (ha : (a : UnitAddCircle) ≠ 0) :
    Integrable (evenIntegrand a) (volume.restrict (Ioi 0)) := by
  have h : MellinConvergent (hurwitzEvenFEPair a).f_modif (-1 / 2) :=
    ((hurwitzEvenFEPair a).isStrongFEPair_toStrongFEPair.hasMellin (-1 / 2)).1
  have h' : Integrable (fun t : ℝ => ((evenIntegrand a t : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
    Integrable.congr h (mellin_integrand_ae_eq ha)
  simpa using h'.re

private theorem rpow_neg_three_halves_mul {t : ℝ} (ht : 0 < t) :
    t ^ (-(3 / 2 : ℝ)) * t = t ^ (-(1 / 2 : ℝ)) := by
  rw [show -(1 / 2 : ℝ) = -(3 / 2) + 1 by norm_num, Real.rpow_add ht, Real.rpow_one]

/-- Differentiation under the integral sign in the Hurwitz parameter. -/
private theorem hasDerivAt_integral_evenIntegrand {a₀ : ℝ} (ha : a₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun a => ∫ t in Ioi (0 : ℝ), evenIntegrand a t)
      (∫ t in Ioi (0 : ℝ), t ^ (-(3 / 2 : ℝ)) * (-2 * Real.pi * t * oddKernel a₀ t)) a₀ := by
  set δ := min a₀ (1 - a₀) / 2 with hδ
  have hm : 0 < min a₀ (1 - a₀) := lt_min ha.1 (by linarith [ha.2])
  have hδ0 : 0 < δ := by positivity
  have hball : ∀ a ∈ Metric.ball a₀ δ, δ ≤ a ∧ a ≤ 1 - δ := by
    intro a h
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h
    have h1 := min_le_left a₀ (1 - a₀)
    have h2 := min_le_right a₀ (1 - a₀)
    constructor <;> linarith
  set bound : ℝ → ℝ := fun t => 2 * Real.pi * ((Ioc 0 1).indicator (fun _ => 6 * sinBound) t +
    oddBound * Real.exp (Real.pi * δ ^ 2) * Real.exp (-(Real.pi * δ ^ 2) * t)) with hbound
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ => t ^ (-(3 / 2 : ℝ)) * (-2 * Real.pi * t * oddKernel a₀ t))
      (volume.restrict (Ioi 0)) :=
    (measurable_id.pow_const _).aestronglyMeasurable.mul
      ((measurable_id.const_mul _).aestronglyMeasurable.mul
        ((continuousOn_oddKernel a₀).aestronglyMeasurable measurableSet_Ioi))
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ a ∈ Metric.ball a₀ δ,
      ‖t ^ (-(3 / 2 : ℝ)) * (-2 * Real.pi * t * oddKernel a t)‖ ≤ bound t := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht a hab => ?_)
    have ht' : (0 : ℝ) < t := ht
    obtain ⟨ha1, ha2⟩ := hball a hab
    have hrw : ‖t ^ (-(3 / 2 : ℝ)) * (-2 * Real.pi * t * oddKernel a t)‖ =
        2 * Real.pi * (t ^ (-(1 / 2 : ℝ)) * |oddKernel a t|) := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht' _),
        abs_of_pos ht', abs_of_neg (by nlinarith [Real.pi_pos] : -2 * Real.pi < 0),
        ← rpow_neg_three_halves_mul ht']
      ring
    have hY : 0 ≤ oddBound * Real.exp (Real.pi * δ ^ 2) * Real.exp (-(Real.pi * δ ^ 2) * t) :=
      mul_nonneg (mul_nonneg oddBound_nonneg (Real.exp_pos _).le) (Real.exp_pos _).le
    rw [hrw, hbound]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [indicator_of_mem (show t ∈ Ioc 0 1 from ⟨ht', ht1⟩)]
      linarith [rpow_mul_abs_oddKernel_le a ht' ht1]
    · rw [indicator_of_notMem (fun h => absurd h.2 (not_le.mpr ht1)), zero_add]
      have h1 := abs_oddKernel_le_large hδ0.le ha1 ha2 ht1.le
      have h2 : t ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by norm_num)
      have h3 : Real.exp (-(Real.pi * δ ^ 2 * (t - 1))) =
          Real.exp (Real.pi * δ ^ 2) * Real.exp (-(Real.pi * δ ^ 2) * t) := by
        rw [← Real.exp_add]; ring_nf
      calc t ^ (-(1 / 2 : ℝ)) * |oddKernel a t| ≤ 1 * |oddKernel a t| :=
            mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        _ ≤ oddBound * Real.exp (-(Real.pi * δ ^ 2 * (t - 1))) := by rw [one_mul]; exact h1
        _ = _ := by rw [h3]; ring
  have bound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    have i1 : Integrable ((Ioc 0 1).indicator (fun _ : ℝ => 6 * sinBound))
        (volume.restrict (Ioi 0)) :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))).restrict
    have i2 : Integrable (fun t : ℝ => oddBound * Real.exp (Real.pi * δ ^ 2) *
        Real.exp (-(Real.pi * δ ^ 2) * t)) (volume.restrict (Ioi 0)) :=
      (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < Real.pi * δ ^ 2)).const_mul _
    exact (i1.add i2).const_mul (2 * Real.pi)
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ a ∈ Metric.ball a₀ δ,
      HasDerivAt (fun b => evenIntegrand b t)
        (t ^ (-(3 / 2 : ℝ)) * (-2 * Real.pi * t * oddKernel a t)) a := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht a _ => ?_)
    exact ((hasDerivAt_evenKernel a ht).sub_const _).const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds a₀ hδ0)
    (Eventually.of_forall fun a => aestronglyMeasurable_evenIntegrand a)
    (integrable_evenIntegrand (coe_ne_zero_of_mem_Ioo ha)) hF'_meas h_bound bound_int h_diff).2

/-- The Mellin integral `∫₀^∞ t^{-1/2} K_a(t) dt` of the odd Hurwitz kernel equals `1 - 2a`. -/
theorem integral_rpow_mul_oddKernel {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * oddKernel a t = 1 - 2 * a := by
  have h1 := hasDerivAt_integral_evenIntegrand ha
  have h2 : HasDerivAt (fun b : ℝ => 1 + 2 * Real.pi * (b ^ 2 - b + 1 / 6))
      (2 * Real.pi * (2 * a - 1)) a := by
    have := ((((hasDerivAt_pow 2 a).sub (hasDerivAt_id a)).add_const (1 / 6)).const_mul
      (2 * Real.pi)).const_add 1
    convert this using 1
    · funext b
      simp only [Pi.sub_apply, id_eq]
    · norm_num
  have h3 : (fun b => ∫ t in Ioi (0 : ℝ), evenIntegrand b t) =ᶠ[𝓝 a]
      fun b : ℝ => 1 + 2 * Real.pi * (b ^ 2 - b + 1 / 6) := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb using integral_evenIntegrand hb
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  have h5 : ∫ t in Ioi (0 : ℝ), t ^ (-(3 / 2 : ℝ)) * (-2 * Real.pi * t * oddKernel a t) =
      -2 * Real.pi * ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * oddKernel a t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [← rpow_neg_three_halves_mul ht]
    ring
  rw [h5] at h4
  have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have h6 : -2 * Real.pi * (∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * oddKernel a t) =
      -2 * Real.pi * (1 - 2 * a) := by rw [h4]; ring
  exact mul_left_cancel₀ (by positivity) h6

/-- **The odd Hurwitz zeta function at `s = 0`**: `hurwitzZetaOdd a 0 = 1/2 - a` for
`0 < a < 1`. -/
theorem hurwitzZetaOdd_zero_of_mem_Ioo {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    hurwitzZetaOdd a 0 = 1 / 2 - a := by
  rw [hurwitzZetaOdd_zero_eq_integral, integral_rpow_mul_oddKernel ha]
  push_cast
  ring

/-! ### Circle calibration: the spectrum `n + a`, `n ∈ ℤ` -/

private theorem signedHeatTrace_int_add (a : ℝ) {t : ℝ} (ht : 0 < t) :
    signedHeatTrace (fun n : ℤ => (n : ℝ) + a) t = (oddKernel a (t / Real.pi) : ℂ) := by
  have h := hasSum_int_oddKernel a (x := t / Real.pi) (by positivity)
  rw [signedHeatTrace, ← (Complex.hasSum_ofReal.mpr h).tsum_eq]
  congr 1
  funext n
  have e : -Real.pi * ((n : ℝ) + a) ^ 2 * (t / Real.pi) = -(((n : ℝ) + a) ^ 2) * t := by
    field_simp
  rw [e, Complex.ofReal_mul]

/-- **Circle calibration**: the eta invariant of the spectrum `{n + a : n ∈ ℤ}` (the operator
`-i d/dθ + a` on the circle) is `1 - 2a` for `0 < a < 1`. -/
theorem spectralEtaZero_int_add {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    spectralEtaZero (fun n : ℤ => (n : ℝ) + a) = 1 - 2 * a := by
  set c := min a (1 - a)
  have hc : 0 < c := lt_min ha.1 (by linarith [ha.2])
  have hgap : ∀ n : ℤ, (n : ℝ) + a = 0 ∨ c ≤ |(n : ℝ) + a| := fun n => Or.inr (by
    rcases le_or_gt 0 n with h | h
    · have h' : (0 : ℝ) ≤ n := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith [ha.1])]
      linarith [min_le_left a (1 - a)]
    · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      rw [abs_of_neg (by linarith [ha.2])]
      linarith [min_le_right a (1 - a)])
  have hσ : Summable fun n : ℤ => |(n : ℝ) + a| ^ (-(2 : ℝ)) := by
    refine ((Real.summable_one_div_int_add_rpow a 2).mpr one_lt_two).congr (fun n => ?_)
    rw [Real.rpow_neg (abs_nonneg _), one_div]
  have hb : signedHeatTrace (fun n : ℤ => (n : ℝ) + a) =O[𝓝[>] 0]
      (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    refine IsBigO.of_bound (6 * sinBound) ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    rw [signedHeatTrace_int_add a ht.1, Complex.norm_real, Real.norm_eq_abs, neg_zero,
      Real.rpow_zero, norm_one, mul_one]
    have hx0 : 0 < t / Real.pi := div_pos ht.1 Real.pi_pos
    have hx1 : t / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr ht.2.le
    have h1 := rpow_mul_abs_oddKernel_le a hx0 hx1
    have h2 : 1 ≤ (t / Real.pi) ^ (-(1 / 2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1 (by norm_num)
    nlinarith [abs_nonneg (oddKernel a (t / Real.pi))]
  have hG : DifferentiableOn ℂ (fun s => 2 * hurwitzZetaOdd a s) {s : ℂ | 2 * 0 - 1 < s.re} :=
    ((differentiable_hurwitzZetaOdd a).const_mul 2).differentiableOn
  have hGeq : ∀ s : ℂ, 1 < s.re →
      2 * hurwitzZetaOdd a s = spectralEta (fun n : ℤ => (n : ℝ) + a) s := by
    intro s hs
    rw [← ((hasSum_int_hurwitzZetaOdd a hs).mul_left 2).tsum_eq, spectralEta]
    congr 1
    funext n
    ring
  have h := eq_spectralEtaZero_of_differentiableOn _ hc hgap hσ hb (by norm_num) hG hGeq
  rw [← h, hurwitzZetaOdd_zero_of_mem_Ioo ha]
  ring

/-- The circle spectrum `n + a` (`0 < a < 1`) has no zero mode, so its reduced eta invariant
is `1/2 - a`. -/
theorem reducedSpectralEtaZero_int_add {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    reducedSpectralEtaZero (fun n : ℤ => (n : ℝ) + a) = 1 / 2 - a := by
  have hk : spectralKernelDim (fun n : ℤ => (n : ℝ) + a) = 0 := by
    rw [spectralKernelDim, Nat.card_eq_zero]
    left
    constructor
    rintro ⟨n, hn⟩
    rcases le_or_gt 0 n with h | h
    · have h' : (0 : ℝ) ≤ n := by exact_mod_cast h
      linarith [ha.1]
    · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      linarith [ha.2]
  rw [reducedSpectralEtaZero, spectralEtaZero_int_add ha, hk]
  push_cast
  ring

end IndexTheory.SpectralEta

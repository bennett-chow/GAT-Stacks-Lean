/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostLinearGaussianTailCore

/-! # The one-sided Gaussian tail of an almost linear function

Bamler III, arXiv:2009.03243v2, proof of `Lem_almost_linear_Gaussian`, for a super-Ricci
family and the conjugate measure at backward time `r ^ 2`. The steps are: the
`L ^ 2`-Poincaré inequality; the smooth odd truncation at level `2 Z r` and its mean;
the log-Sobolev entropy bound on `(0, λ₀]`; Herbst and Chernoff.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving ProbabilityTheory
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar exponent in the one-sided tail, with `w = Z - 4 / Z`, `λ₀ = w / (2 r)`,
and truncation level `R = 2 Z r`. -/
theorem almostLinear_tail_exponent_le {Z δ r : ℝ} (hr : 0 < r) (hZ : 3 ≤ Z) (hδ0 : 0 ≤ δ) :
    -((Z - 4 / Z) / (2 * r)) * ((Z - 4 / Z) * r) + r ^ 2 * (1 + δ *
      Real.exp (2 * ((Z - 4 / Z) / (2 * r) * (2 * Z * r)))) * ((Z - 4 / Z) / (2 * r)) ^ 2 ≤
      2 - Z ^ 2 / 4 + δ * Real.exp (2 * Z ^ 2) * Z ^ 2 / 4 := by
  have hZpos : 0 < Z := by linarith
  obtain ⟨w, hw_def⟩ : ∃ w, w = Z - 4 / Z := ⟨_, rfl⟩
  rw [← hw_def]
  have h4Z : 4 / Z ≤ 4 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hZ
  have hw : 0 < w := by rw [hw_def]; linarith
  have hwZ : w ≤ Z := by rw [hw_def]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hZpos]
  have hw2 : Z ^ 2 - 8 ≤ w ^ 2 := by
    have : w ^ 2 = Z ^ 2 - 8 + 16 / Z ^ 2 := by rw [hw_def]; field_simp; ring
    rw [this]
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg Z)]
  have hlR : w / (2 * r) * (2 * Z * r) = w * Z := by field_simp
  rw [hlR]
  have hlu : -(w / (2 * r)) * (w * r) = -(w ^ 2 / 2) := by field_simp
  have hl2 : r ^ 2 * (w / (2 * r)) ^ 2 = w ^ 2 / 4 := by field_simp; ring
  have hE : Real.exp (2 * (w * Z)) ≤ Real.exp (2 * Z ^ 2) :=
    Real.exp_le_exp.mpr (by rw [sq]; linarith [mul_le_mul_of_nonneg_right hwZ hZpos.le])
  have hw2' : w ^ 2 ≤ Z ^ 2 := by rw [sq, sq]; exact mul_self_le_mul_self hw.le hwZ
  have hδE : δ * Real.exp (2 * (w * Z)) * w ^ 2 ≤ δ * Real.exp (2 * Z ^ 2) * Z ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hE hδ0) hw2' (sq_nonneg _)
      (mul_nonneg hδ0 (Real.exp_pos _).le)
  have hcl : r ^ 2 * (1 + δ * Real.exp (2 * (w * Z))) * (w / (2 * r)) ^ 2 =
      (1 + δ * Real.exp (2 * (w * Z))) * w ^ 2 / 4 := by
    linear_combination (1 + δ * Real.exp (2 * (w * Z))) * hl2
  rw [hlu, hcl]
  linarith [hδE, hw2]

/-- The log-Sobolev entropy bound on `(0, λ₀]` for a bounded smooth test whose gradient
square exceeds one by at most `A`, with `∫ A ≤ δ`. -/
theorem conjugateKernel_entropy_le_of_gradient_excess
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hts : t - s = r ^ 2) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (z : M) (V : TangentSpace I z),
      -2 * ricciTensor (g q) z V V ≤ deriv (fun u => (g u).inner z V V) q)
    (x : M) {X : M → ℝ} (hX : ContMDiff I 𝓘(ℝ, ℝ) ∞ X) {A : M → ℝ} (hAc : Continuous A)
    {R δ l : ℝ} (hR : 0 ≤ R) (hXb : ∀ z, |X z| ≤ R)
    (hNX : ∀ z, (g s).inner z (gradientFun (g s) X z) (gradientFun (g s) X z) ≤ 1 + A z)
    (hA0 : ∀ z, 0 ≤ A z)
    (hA : (∫ z, A z ∂conjugateKernelMeasure g K t x s) ≤ δ) :
    ∀ q ∈ Ioc 0 l, q * (∫ z, X z * Real.exp (q * X z) ∂conjugateKernelMeasure g K t x s) -
      mgf X (conjugateKernelMeasure g K t x s) q *
        Real.log (mgf X (conjugateKernelMeasure g K t x s) q) ≤
      r ^ 2 * (1 + δ * Real.exp (2 * (l * R))) * q ^ 2 *
        mgf X (conjugateKernelMeasure g K t x s) q := by
  intro q hq
  obtain ⟨ν, hν⟩ : ∃ ν, ν = conjugateKernelMeasure g K t x s := ⟨_, rfl⟩
  rw [← hν] at hA ⊢
  have : IsProbabilityMeasure ν := hν ▸ hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hint (f : M → ℝ) (hf : Continuous f) : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hXc : Continuous X := hX.continuous
  have hexp_int : ∀ q : ℝ, Integrable (fun z => Real.exp (q * X z)) ν := fun q =>
    hint _ (Real.continuous_exp.comp (continuous_const.mul hXc))
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => Real.exp (q * X z)) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hX)
  have hb := (kernelEvolution_two_logSobolev hK hg has hst htb
    (fun z => Real.exp (q * X z)) he (fun z => Real.exp_pos _) hSR x).2
  simp_rw [Real.log_exp,
    gradient_exp_information (g s) (hX.mdifferentiable (by simp) _) q] at hb
  rw [← hν, hts] at hb
  have hq0 : 0 ≤ q := hq.1.le
  have hqR : q * R ≤ l * R := mul_le_mul_of_nonneg_right hq.2 hR
  have hid' : (∫ z, Real.exp (q * X z) * (q * X z) ∂ν) =
      q * (∫ z, X z * Real.exp (q * X z) ∂ν) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (fun z => by ring))
  have hm : (∫ z, Real.exp (q * X z) ∂ν) = mgf X ν q := rfl
  rw [hid', hm] at hb
  have hpt : ∀ z, q ^ 2 * Real.exp (q * X z) *
      (g s).inner z (gradientFun (g s) X z) (gradientFun (g s) X z) ≤
      q ^ 2 * Real.exp (q * X z) + q ^ 2 * Real.exp (q * R) * A z := by
    intro z
    have hxe : Real.exp (q * X z) ≤ Real.exp (q * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_abs_le (hXb z)) hq0)
    have h1 := mul_le_mul_of_nonneg_left (hNX z)
      (by positivity : 0 ≤ q ^ 2 * Real.exp (q * X z))
    have h2 := mul_le_mul_of_nonneg_right hxe (hA0 z)
    have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
    nlinarith [mul_le_mul_of_nonneg_left h2 hq2]
  have hNXc : Continuous (fun z => (g s).inner z (gradientFun (g s) X z)
      (gradientFun (g s) X z)) := normGradSqFun_continuous (g s) hX
  have hi1 : Integrable (fun z => q ^ 2 * Real.exp (q * X z)) ν :=
    hint _ (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hXc)))
  have hi2 : Integrable (fun z => q ^ 2 * Real.exp (q * R) * A z) ν :=
    hint _ (continuous_const.mul hAc)
  have hI : (∫ z, q ^ 2 * Real.exp (q * X z) *
      (g s).inner z (gradientFun (g s) X z) (gradientFun (g s) X z) ∂ν) ≤
      ∫ z, (q ^ 2 * Real.exp (q * X z) + q ^ 2 * Real.exp (q * R) * A z) ∂ν :=
    integral_mono
      (hint _ ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul hXc))).mul hNXc)) (hi1.add hi2) hpt
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, hm] at hI
  have hlow : Real.exp (-(q * R)) ≤ mgf X ν q := by
    have h := integral_mono (integrable_const (Real.exp (-(q * R)))) (hexp_int q)
      (fun z => Real.exp_le_exp.mpr (by
        have := neg_le_of_abs_le (hXb z)
        nlinarith))
    rwa [integral_const, probReal_univ, one_smul] at h
  have hEq : Real.exp (q * R) ≤ Real.exp (2 * (l * R)) * mgf X ν q := by
    have : Real.exp (q * R) = Real.exp (2 * (q * R)) * Real.exp (-(q * R)) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hlow (Real.exp_pos _).le
      (Real.exp_pos _).le
  have hAn : 0 ≤ ∫ z, A z ∂ν := integral_nonneg hA0
  have hfin : q ^ 2 * Real.exp (q * R) * (∫ z, A z ∂ν) ≤
      q ^ 2 * (δ * Real.exp (2 * (l * R))) * mgf X ν q := by
    calc q ^ 2 * Real.exp (q * R) * (∫ z, A z ∂ν)
        ≤ q ^ 2 * (Real.exp (2 * (l * R)) * mgf X ν q) * δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hEq (sq_nonneg q)) hA hAn
            (mul_nonneg (sq_nonneg q) (mul_nonneg (Real.exp_pos _).le
              (mgf_pos (hexp_int q)).le))
      _ = _ := by ring
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  calc _ ≤ r ^ 2 * ∫ z, q ^ 2 * Real.exp (q * X z) *
        (g s).inner z (gradientFun (g s) X z) (gradientFun (g s) X z) ∂ν := hb
    _ ≤ r ^ 2 * (q ^ 2 * mgf X ν q + q ^ 2 * Real.exp (q * R) * ∫ z, A z ∂ν) :=
        mul_le_mul_of_nonneg_left hI hr2
    _ ≤ r ^ 2 * (q ^ 2 * mgf X ν q + q ^ 2 * (δ * Real.exp (2 * (l * R))) * mgf X ν q) := by
        gcongr
    _ = _ := by ring

/-- The upper tail of an almost linear mean-zero function at level `Z r`, for `Z ≥ 3`. -/
theorem conjugateKernel_upper_tail_of_almost_linear
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hr : 0 < r) (hts : t - s = r ^ 2) (has : a ≤ s) (htb : t ≤ b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (z : M) (V : TangentSpace I z),
      -2 * ricciTensor (g q) z V V ≤ deriv (fun u => (g u).inner z V V) q)
    (x : M) {y : M → ℝ} (hy : ContMDiff I 𝓘(ℝ, ℝ) ∞ y) {δ Z : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hZ : 3 ≤ Z)
    (hD : (∫ z, |(g s).inner z (gradientFun (g s) y z) (gradientFun (g s) y z) - 1|
      ∂conjugateKernelMeasure g K t x s) ≤ δ)
    (hmean : (∫ z, y z ∂conjugateKernelMeasure g K t x s) = 0) :
    (conjugateKernelMeasure g K t x s).real {z | Z * r ≤ y z} ≤
      Real.exp (2 - Z ^ 2 / 4 + δ * Real.exp (2 * Z ^ 2) * Z ^ 2 / 4) := by
  have hst : s < t := by nlinarith [sq_pos_of_pos hr]
  have hZpos : 0 < Z := by linarith
  have hprob := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let N : M → ℝ := fun z => (g s).inner z (gradientFun (g s) y z) (gradientFun (g s) y z)
  have hNc : Continuous N := normGradSqFun_continuous (g s) hy
  have hN0 : ∀ z, 0 ≤ N z := fun z => metric_inner_self_nonneg (g s) z _
  have hint (f : M → ℝ) (hf : Continuous f) :
      Integrable f (conjugateKernelMeasure g K t x s) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAc : Continuous (fun z => |N z - 1|) := (hNc.sub continuous_const).abs
  -- The gradient energy.
  have hNint : ∫ z, N z ∂conjugateKernelMeasure g K t x s ≤ 1 + δ := by
    have h1 : ∫ z, N z ∂conjugateKernelMeasure g K t x s ≤
        ∫ z, (1 + |N z - 1|) ∂conjugateKernelMeasure g K t x s :=
      integral_mono (hint N hNc) (hint _ (continuous_const.add hAc))
        (fun z => by linarith [le_abs_self (N z - 1)])
    rw [integral_add (integrable_const _) (hint _ hAc), integral_const, probReal_univ,
      one_smul] at h1
    linarith [hD]
  -- The L2-Poincare inequality.
  have hy2 : ∫ z, y z ^ 2 ∂conjugateKernelMeasure g K t x s ≤ 4 * r ^ 2 := by
    have hp := (kernelEvolution_two_poincare hK hg has hst htb y hy hSR x).2
    rw [variance_eq_integral hy.continuous.aemeasurable, hmean, hts] at hp
    simp only [sub_zero] at hp
    have h2 : 2 * r ^ 2 * ∫ z, N z ∂conjugateKernelMeasure g K t x s ≤ 2 * r ^ 2 * (1 + δ) :=
      mul_le_mul_of_nonneg_left hNint (by positivity)
    nlinarith
  -- The smooth odd truncation at level 2 Z r.
  obtain ⟨C₀, -, hcut⟩ := Real.exists_smooth_truncation
  have hR : 0 < 2 * Z * r := by positivity
  obtain ⟨η, hη, hodd, hbd, hid, hd, -, -, -, -⟩ := hcut (2 * Z * r) hR
  have hηd : Differentiable ℝ η := hη.differentiable (by simp)
  have hρ : 0 < Z * r := by positivity
  obtain ⟨hmove, hge⟩ := truncation_sub_le_and_ge hηd hodd hd hρ
    (fun u hu => hid u (by rw [show 2 * Z * r / 2 = Z * r by ring]; exact hu))
  let X : M → ℝ := fun z => η (y z)
  have hX : ContMDiff I 𝓘(ℝ, ℝ) ∞ X := hη.contMDiff.comp hy
  have hXc : Continuous X := hX.continuous
  -- The mean of the truncation.
  have hEX : |∫ z, X z ∂conjugateKernelMeasure g K t x s| ≤ 4 * r / Z := by
    have he : ∫ z, X z ∂conjugateKernelMeasure g K t x s =
        ∫ z, (X z - y z) ∂conjugateKernelMeasure g K t x s := by
      rw [integral_sub (hint X hXc) (hint y hy.continuous), hmean, sub_zero]
    rw [he]
    calc |∫ z, (X z - y z) ∂conjugateKernelMeasure g K t x s|
        ≤ ∫ z, |X z - y z| ∂conjugateKernelMeasure g K t x s := abs_integral_le_integral_abs
      _ ≤ ∫ z, y z ^ 2 / (Z * r) ∂conjugateKernelMeasure g K t x s :=
        integral_mono (hint _ (hXc.sub hy.continuous).abs)
          (hint _ ((hy.continuous.pow 2).div_const _)) (fun z => hmove (y z))
      _ = (∫ z, y z ^ 2 ∂conjugateKernelMeasure g K t x s) / (Z * r) := integral_div _ _
      _ ≤ (4 * r ^ 2) / (Z * r) := by gcongr
      _ = 4 * r / Z := by field_simp
  -- The gradient of the truncation.
  have hNX : ∀ z, (g s).inner z (gradientFun (g s) X z) (gradientFun (g s) X z) ≤
      1 + |N z - 1| := by
    intro z
    have hc := gradientFun_comp (g s) (hηd (y z)) (hy.mdifferentiable (by simp) z)
    change (g s).inner z (gradientFun (g s) (fun w => η (y w)) z)
      (gradientFun (g s) (fun w => η (y w)) z) ≤ _
    have hsq : (g s).inner z (deriv η (y z) • gradientFun (g s) y z)
        (deriv η (y z) • gradientFun (g s) y z) = deriv η (y z) * deriv η (y z) * N z := by
      simp [N, mul_assoc]
    rw [hc, hsq]
    have h1 := hd (y z)
    have hn := hN0 z
    have h2 : deriv η (y z) * deriv η (y z) ≤ 1 := by nlinarith [h1.1, h1.2]
    have h3 : deriv η (y z) * deriv η (y z) * N z ≤ N z := by
      nlinarith [mul_le_mul_of_nonneg_right h2 hn]
    linarith [le_abs_self (N z - 1)]
  -- Log-Sobolev, Herbst and Chernoff.
  have hl : 0 ≤ (Z - 4 / Z) / (2 * r) := by
    have h4Z : 4 / Z ≤ 4 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hZ
    have : 0 ≤ Z - 4 / Z := by linarith
    positivity
  have hent := conjugateKernel_entropy_le_of_gradient_excess hK hg hts has hst htb hSR x hX
    hAc hR.le (fun z => hbd (y z)) hNX (fun z => abs_nonneg _) hD
    (l := (Z - 4 / Z) / (2 * r))
  have ht := centered_tail_le_of_entropy_bound_Ioc _ X
    (fun q => hint _ (Real.continuous_exp.comp (continuous_const.mul hXc))) hl hent
    ((Z - 4 / Z) * r)
  have hsub : {z | Z * r ≤ y z} ⊆
      {z | (Z - 4 / Z) * r ≤ X z - ∫ z, X z ∂conjugateKernelMeasure g K t x s} := by
    intro z hz
    have h1 := hge (y z) hz
    have h2 := (abs_le.mp hEX).2
    have h3 : (Z - 4 / Z) * r = Z * r - 4 * r / Z := by ring
    change (Z - 4 / Z) * r ≤ η (y z) - _
    linarith
  calc (conjugateKernelMeasure g K t x s).real {z | Z * r ≤ y z}
      ≤ (conjugateKernelMeasure g K t x s).real
          {z | (Z - 4 / Z) * r ≤ X z - ∫ z, X z ∂conjugateKernelMeasure g K t x s} :=
        measureReal_mono hsub
    _ ≤ _ := ht
    _ ≤ _ := Real.exp_le_exp.mpr (almostLinear_tail_exponent_le hr hZ hδ0)

end RicciFlow.Bamler.Structure

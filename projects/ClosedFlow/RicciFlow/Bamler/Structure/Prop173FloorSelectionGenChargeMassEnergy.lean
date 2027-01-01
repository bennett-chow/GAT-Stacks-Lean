/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalMacroAdjointL2
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenStartupKernel

/-! # Weighted macroscopic energies of an original row in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_R_omega_n2_omega`
(line 6575), `eq_square_omega_Kato_Lp_bound` and the weighted integration following
`eq_int_tauR_computation`. Dimension-`n` forms of `original_macro_adjoint_energy_integrable_and_le`,
`actual_macro_adjoint_coefficient_sq_le` and `original_macro_adjoint_coefficient_l2`:

* `chargeMass_adjoint_coefficient_sq_le_gen`: with `τ ∈ [1/2, 4]` and `R² ≤ n |Ric|²`, the
  square of the dimension-`n` adjoint coefficient `χ' + χ (α (n/(2τ) - R) + (α² - α) |∇f|²)`
  is at most `(16 M² + 2 n² + 8 n + 64) (τ |Ric|² + τ |∇f|⁴ + 1/τ)`;
* `ClosedUnitRicciSource.chargeMass_weighted_energy_le_gen`: on an original row, every
  continuous `L ≤ C (τ |Ric|² + τ |∇f|⁴ + 1/τ) e^{2αf}` has `∫_{-4}^{-1/2} ∫ L dν ≤ C Ce(n, A)`.
  The deep entropy at age eight comes from the unit entropy and the static scalar floor
  (`entropy_lower_at_unit_past_age_gen`), and the improved energy
  (`improved_weighted_energy_integrable_and_le_log`) holds for `α ≤ 1/(5120 (n + 2))`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure

/-! ## The pointwise coefficient bound -/

private theorem four_sum_sq_le_gen (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

/-- The pointwise constant of the dimension-`N` adjoint coefficient. -/
def chargeMassCoefficientConstantGen (N M : ℝ) : ℝ := 16 * M ^ 2 + 2 * N ^ 2 + 8 * N + 64

/-- **Dimension-`N` adjoint coefficient, scalar form.** For `τ ∈ [1/2, 4]`, `α, χ ∈ [0, 1]`,
`|χ'| ≤ M` and `R² ≤ N A`, `(χ' + χ (α (N/(2τ) - R) + (α² - α) Q))²` is at most
`(16 M² + 2 N² + 8 N + 64) (τ A + τ Q² + 1/τ)`. -/
theorem chargeMass_adjoint_coefficient_sq_le_gen
    {N τ R Q A α χ χd M : ℝ} (hN : 0 ≤ N) (hτ : τ ∈ Icc (1 / 2 : ℝ) 4)
    (hA : 0 ≤ A) (htrace : R ^ 2 ≤ N * A)
    (hα : α ∈ Icc (0 : ℝ) 1) (hχ : χ ∈ Icc (0 : ℝ) 1) (hder : |χd| ≤ M) :
    (χd + χ * (α * (N / (2 * τ) - R) + (α ^ 2 - α) * Q)) ^ 2 ≤
      chargeMassCoefficientConstantGen N M * (τ * A + τ * Q ^ 2 + 1 / τ) := by
  have hτ0 : 0 < τ := by linarith only [hτ.1]
  have hM : 0 ≤ M := (abs_nonneg _).trans hder
  have hac0 : 0 ≤ α * χ := mul_nonneg hα.1 hχ.1
  have hac1 : α * χ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hα.2 hχ.1).trans (by simpa using hχ.2)
  have hacsq : (α * χ) ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hac0 zero_le_one).mpr hac1
  have hαsq : α ^ 2 ≤ α := by
    nlinarith only [mul_nonneg hα.1 (sub_nonneg.mpr hα.2)]
  have hmabs : |α ^ 2 - α| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hαsq)]
    nlinarith only [sq_nonneg α, hα.2]
  have hcoefabs : |(α ^ 2 - α) * χ| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hχ.1]
    exact (mul_le_mul_of_nonneg_right hmabs hχ.1).trans (by simpa using hχ.2)
  have hcoefs : ((α ^ 2 - α) * χ) ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using
      (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hcoefabs
  have hdsq : χd ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).mpr hder
  have htsq : ((α * χ) * (N / (2 * τ))) ^ 2 ≤ (N / (2 * τ)) ^ 2 := by
    simpa only [mul_pow, one_mul] using
      mul_le_mul_of_nonneg_right hacsq (sq_nonneg (N / (2 * τ)))
  have hrsq : (-(α * χ) * R) ^ 2 ≤ R ^ 2 := by
    simpa only [mul_pow, neg_sq, one_mul] using
      mul_le_mul_of_nonneg_right hacsq (sq_nonneg R)
  have hqsq : (((α ^ 2 - α) * χ) * Q) ^ 2 ≤ Q ^ 2 := by
    simpa only [mul_pow, one_mul] using
      mul_le_mul_of_nonneg_right hcoefs (sq_nonneg Q)
  have hfour := four_sum_sq_le_gen χd ((α * χ) * (N / (2 * τ)))
    (-(α * χ) * R) (((α ^ 2 - α) * χ) * Q)
  have hsplit : χd + χ * (α * (N / (2 * τ) - R) + (α ^ 2 - α) * Q) =
      χd + (α * χ) * (N / (2 * τ)) + (-(α * χ) * R) + (((α ^ 2 - α) * χ) * Q) := by ring
  have hid : (N / (2 * τ)) ^ 2 = N ^ 2 / 4 * (1 / τ) ^ 2 := by
    field_simp
    ring
  have hinv1 : 1 / τ ≤ 2 := by
    rw [div_le_iff₀ hτ0]
    linarith only [hτ.1]
  have hinv0 : 0 ≤ 1 / τ := by positivity
  have hinvsq : (1 / τ) ^ 2 ≤ 2 * (1 / τ) := by nlinarith only [hinv1, hinv0]
  have hτinv : τ * (1 / τ) = 1 := by field_simp
  have hMτ : M ^ 2 ≤ 4 * (M ^ 2 * (1 / τ)) := by
    have h4 : 1 ≤ 4 * (1 / τ) := by
      rw [show 4 * (1 / τ) = 4 / τ by ring, le_div_iff₀ hτ0]
      linarith only [hτ.2]
    nlinarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg M)]
  have hAτ : A ≤ 2 * (τ * A) := by nlinarith only [mul_le_mul_of_nonneg_right hτ.1 hA]
  have hQτ : Q ^ 2 ≤ 2 * (τ * Q ^ 2) := by
    nlinarith only [mul_le_mul_of_nonneg_right hτ.1 (sq_nonneg Q)]
  have hNA : N * A ≤ 2 * N * (τ * A) := by nlinarith only [mul_le_mul_of_nonneg_left hAτ hN]
  have hN2 : N ^ 2 / 4 * (1 / τ) ^ 2 ≤ N ^ 2 / 2 * (1 / τ) := by
    nlinarith only [mul_le_mul_of_nonneg_left hinvsq (by positivity : (0 : ℝ) ≤ N ^ 2 / 4)]
  rw [hsplit]
  rw [hid] at htsq
  unfold chargeMassCoefficientConstantGen
  have hτA : 0 ≤ τ * A := mul_nonneg hτ0.le hA
  have hτQ : 0 ≤ τ * Q ^ 2 := mul_nonneg hτ0.le (sq_nonneg Q)
  nlinarith only [hfour, hdsq, htsq, hrsq, hqsq, htrace, hMτ, hNA, hQτ, hN2, hτA, hτQ, hinv0,
    hN, mul_nonneg hN hτA, mul_nonneg (sq_nonneg N) hτA, mul_nonneg (sq_nonneg N) hτQ,
    mul_nonneg (sq_nonneg M) hτA, mul_nonneg (sq_nonneg M) hτQ, mul_nonneg hN hτQ,
    mul_nonneg hN hinv0, mul_nonneg (sq_nonneg M) hinv0]

/-- The scalar curvature and the constant `1` are dominated by the same density. -/
theorem chargeMass_scalar_sq_le_gen
    {N τ R Q A M : ℝ} (hN : 0 ≤ N) (hτ : τ ∈ Icc (1 / 2 : ℝ) 4)
    (hA : 0 ≤ A) (htrace : R ^ 2 ≤ N * A) :
    R ^ 2 ≤ chargeMassCoefficientConstantGen N M * (τ * A + τ * Q ^ 2 + 1 / τ) ∧
      1 ≤ chargeMassCoefficientConstantGen N M * (τ * A + τ * Q ^ 2 + 1 / τ) := by
  have hτ0 : 0 < τ := by linarith only [hτ.1]
  have hτA : 0 ≤ τ * A := mul_nonneg hτ0.le hA
  have hτQ : 0 ≤ τ * Q ^ 2 := mul_nonneg hτ0.le (sq_nonneg Q)
  have hinv0 : 0 ≤ 1 / τ := by positivity
  have h4 : 1 ≤ 4 * (1 / τ) := by
    rw [show 4 * (1 / τ) = 4 / τ by ring, le_div_iff₀ hτ0]
    linarith only [hτ.2]
  have hAτ : A ≤ 2 * (τ * A) := by nlinarith only [mul_le_mul_of_nonneg_right hτ.1 hA]
  have hC : 64 ≤ chargeMassCoefficientConstantGen N M := by
    unfold chargeMassCoefficientConstantGen
    nlinarith only [sq_nonneg M, sq_nonneg N, hN]
  have hCN : 2 * N ≤ chargeMassCoefficientConstantGen N M := by
    unfold chargeMassCoefficientConstantGen
    nlinarith only [sq_nonneg M, sq_nonneg N, hN]
  have hsum0 : 0 ≤ τ * A + τ * Q ^ 2 + 1 / τ := by positivity
  constructor
  · have h1 : R ^ 2 ≤ 2 * N * (τ * A) := htrace.trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hAτ hN])
    have h2 : 2 * N * (τ * A) ≤ chargeMassCoefficientConstantGen N M * (τ * A) :=
      mul_le_mul_of_nonneg_right hCN hτA
    have h3 : chargeMassCoefficientConstantGen N M * (τ * A) ≤
        chargeMassCoefficientConstantGen N M * (τ * A + τ * Q ^ 2 + 1 / τ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hτQ, hinv0]) (by linarith only [hC])
    linarith only [h1, h2, h3]
  · have h3 : chargeMassCoefficientConstantGen N M * (1 / τ) ≤
        chargeMassCoefficientConstantGen N M * (τ * A + τ * Q ^ 2 + 1 / τ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hτQ, hτA]) (by linarith only [hC])
    nlinarith only [h3, h4, hC, hinv0]

/-! ## The weighted energy on an original row -/

/-- The entropy level at age eight in dimension `d`. -/
def chargeMassEntropyLevelGen (d : ℕ) (A : ℝ) : ℝ :=
  A + (d : ℝ) / 2 * Real.log (8 * (1 + 2 * (8 - 1) / (d : ℝ)))

/-- The improved-energy budget in dimension `d`, made positive. -/
def chargeMassEnergyConstantGen (d : ℕ) (A : ℝ) : ℝ :=
  max 0 (improvedL2TimeConstant d (chargeMassEntropyLevelGen d A) * |Real.log (1 / 10)|) + 1

theorem chargeMassEnergyConstantGen_pos (d : ℕ) (A : ℝ) : 0 < chargeMassEnergyConstantGen d A := by
  unfold chargeMassEnergyConstantGen
  have := le_max_left (0 : ℝ)
    (improvedL2TimeConstant d (chargeMassEntropyLevelGen d A) * |Real.log (1 / 10)|)
  linarith only [this]

universe u uE
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **Weighted energy domination on an original row, dimension `n`.** Every function `L`,
continuous on the band, with `L ≤ C (τ |Ric|² + τ |∇f|⁴ + 1/τ) e^{2αf}` (`τ = -t`), has
`∫_{-4}^{-1/2} ∫ L dν ≤ C Ce(n, A)`. -/
theorem ClosedUnitRicciSource.chargeMass_weighted_energy_le_gen
    (hn : 0 < Module.finrank ℝ E) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ α : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (C : ℝ) (hC : 0 ≤ C) (L : ℝ → X.data.M → ℝ)
    (hLc : ContinuousOn (Function.uncurry L) (Icc (-4 : ℝ) (-1 / 2) ×ˢ univ))
    (hpoint : ∀ t ∈ Icc (-4 : ℝ) (-1 / 2), ∀ x, L t x ≤ C *
      ((-t) * normSq0S (X.data.S.base.metric t) x 2
          (metricRicciAt (X.data.S.base.metric t) x) +
        (-t) * normGradSqFun (X.data.S.base.metric t)
          (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x ^ 2 +
        1 / (-t)) *
      Real.exp (2 * α * kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x)) :
    IntervalIntegrable (fun t => ∫ x, L t x
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t)
        volume (-4) (-1 / 2) ∧
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, L t x
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤
        C * chargeMassEnergyConstantGen (Module.finrank ℝ E) A := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  let D := Icc (-4 : ℝ) (-1 / 2)
  let ν := fun t => conjugateKernelMeasure g K 0 X.data.basepoint t
  let f := fun t => kernelPotential g K t 0 X.data.basepoint
  let q := fun t => normGradSqFun (g t) (f t)
  let e := fun t x => Real.exp (2 * α * f t x)
  let Edens := fun t x => ((-t) * normSq0S (g t) x 2 (metricRicciAt (g t) x) +
    (-t) * normSq0S (g t) x 2 (hessTensorAt (g t) (f t) x) + q t x +
    (-t) * q t x ^ 2 + (1 / (-t)) * Real.exp (α * f t x) + 1 / (-t)) * e t x
  let F := fun t => ∫ x, Edens t x ∂ν t
  let C1 := improvedL2TimeConstant (Module.finrank ℝ E)
    (chargeMassEntropyLevelGen (Module.finrank ℝ E) A) * |Real.log (1 / 10)|
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have hN8 := X.entropy_lower_at_unit_past_age_gen hn A htime hδ ha hJ hN hstatic
    (show (8 : ℝ) ∈ Icc (1 : ℝ) δ⁻¹ from ⟨by norm_num, hinv⟩)
  have hK : IsEvolvingHeatKernel g a 0 K := by
    simpa only [g, S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have ha8 : a ≤ -8 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    change a ≤ _ at hh
    linarith only [hh, hinv]
  have hage : (0 : ℝ) - 2 * (2 : ℝ) ^ 2 = -8 := by norm_num
  have hNbudget : -chargeMassEntropyLevelGen (Module.finrank ℝ E) A ≤
      pointedNashEntropy S.base.metric K (0 - 2 * (2 : ℝ) ^ 2) 0 X.data.basepoint := by
    rw [hage]
    exact hN8
  have hbudget := improved_weighted_energy_integrable_and_le_log S X.data.isSolution
    (T := 0) (r := 2) (θ := 1 / 10) (α := α) hflow hcarrier hg hK
    (by norm_num; exact ha8 : a ≤ 0 - 2 * (2 : ℝ) ^ 2)
    (by norm_num : (0 : ℝ) < 2) le_rfl
    (show (1 / 10 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) from ⟨by norm_num, by norm_num⟩)
    X.data.basepoint hα hNbudget
  have hs : (0 : ℝ) - (11 / 10) * (2 : ℝ) ^ 2 = -22 / 5 := by norm_num
  have hd : (0 : ℝ) - (1 / 10) * (2 : ℝ) ^ 2 = -2 / 5 := by norm_num
  rw [hs, hd] at hbudget
  simp only [zero_sub] at hbudget
  change IntervalIntegrable F volume (-22 / 5) (-2 / 5) ∧
    (∫ t in (-22 / 5)..(-2 / 5), F t) ≤ C1 at hbudget
  have hDtime : D ⊆ Icc a 0 := fun t ht =>
    ⟨by linarith only [ha8, ht.1], by linarith only [ht.2]⟩
  have hbefore : D ⊆ Ico a 0 := fun t ht => ⟨(hDtime ht).1, by linarith only [ht.2]⟩
  have hf := (kernelPotential_contMDiffOn_earlier hK le_rfl X.data.basepoint).mono
    (prod_mono hbefore Subset.rfl)
  have hec : ContinuousOn (Function.uncurry e) (D ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hf.continuousOn.const_mul (2 * α))
  have hFbig : IntegrableOn F (Icc (-22 / 5 : ℝ) (-2 / 5)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hbudget.1
  have hFsmall : IntervalIntegrable F volume (-4) (-1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (hFbig.mono_set (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hFnonneg : 0 ≤ᵐ[volume.restrict (Ioc (-22 / 5 : ℝ) (-2 / 5))] F := by
    change ∀ᵐ t ∂volume.restrict (Ioc (-22 / 5 : ℝ) (-2 / 5)), 0 ≤ F t
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [] with t
    intro ht
    apply integral_nonneg
    intro x
    have hτ : 0 ≤ -t := by linarith only [ht.2]
    have hA := normSq0S_nonneg (g t) x 2 (metricRicciAt (g t) x)
    have hH := normSq0S_nonneg (g t) x 2 (hessTensorAt (g t) (f t) x)
    have hQ := normGradSqFun_nonneg (g t) (f t) x
    dsimp only [Edens, e, q]
    positivity
  have hFbound := (intervalIntegral.integral_mono_interval
    (by norm_num : (-22 / 5 : ℝ) ≤ -4) (by norm_num : (-4 : ℝ) ≤ -1 / 2)
    (by norm_num : (-1 / 2 : ℝ) ≤ -2 / 5) hFnonneg hbudget.1).trans hbudget.2
  have hmean := hK.continuousOn_conjugate_moving_integral hg
    (by linarith only [ha8] : a < 0) le_rfl X.data.basepoint hDtime L hLc
  have hspace (t : ℝ) (ht : t ∈ D) : (∫ x, L t x ∂ν t) ≤ C * F t := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (hDtime ht).1 (hDtime ht).2 le_rfl X.data.basepoint
    have hft : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f t) :=
      hf.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun x => ⟨ht, mem_univ x⟩)
    have hA : Continuous (fun x => normSq0S (g t) x 2 (metricRicciAt (g t) x)) := by
      simpa only [metricRicci_apply] using
        (Tensor.RSTensor.normSq0S_smooth (g t) (metricRicci (g t))).continuous
    have hH := (normSq_hessTensorAt_contMDiff (g t) hft).continuous
    have hQ : Continuous (q t) := (normGradSqFun_contMDiff (g t) hft).continuous
    have hfc : Continuous (f t) := hft.continuous
    have he : Continuous (e t) := continuousOn_univ.mp (hec.uncurry_left t ht)
    have hEt : Continuous (Edens t) := by dsimp only [Edens]; fun_prop
    have hiE := hEt.integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    have hiL := (continuousOn_univ.mp (hLc.uncurry_left t ht)).integrable_of_hasCompactSupport
      (μ := ν t) (HasCompactSupport.of_compactSpace _)
    change (∫ x, L t x ∂ν t) ≤ C * ∫ x, Edens t x ∂ν t
    rw [← integral_const_mul]
    refine integral_mono hiL (hiE.const_mul C) fun x => (hpoint t ht x).trans ?_
    have hτ : 0 ≤ -t := by linarith only [ht.2]
    have hH0 := mul_nonneg hτ (normSq0S_nonneg (g t) x 2 (hessTensorAt (g t) (f t) x))
    have hQ0 := normGradSqFun_nonneg (g t) (f t) x
    have he0 := mul_nonneg (div_nonneg zero_le_one hτ) (Real.exp_nonneg (α * f t x))
    have hbase : (-t) * normSq0S (g t) x 2 (metricRicciAt (g t) x) +
        (-t) * q t x ^ 2 + 1 / (-t) ≤
        (-t) * normSq0S (g t) x 2 (metricRicciAt (g t) x) +
          (-t) * normSq0S (g t) x 2 (hessTensorAt (g t) (f t) x) + q t x +
          (-t) * q t x ^ 2 + (1 / (-t)) * Real.exp (α * f t x) + 1 / (-t) := by
      linarith only [hH0, hQ0, he0]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase hC)
      (Real.exp_nonneg (2 * α * f t x))
    simpa only [Edens, e, q, mul_assoc] using hh
  have hh := intervalIntegral.integral_mono_on (by norm_num : (-4 : ℝ) ≤ -1 / 2)
    (hmean.intervalIntegrable_of_Icc (by norm_num)) (hFsmall.const_mul C) hspace
  rw [intervalIntegral.integral_const_mul] at hh
  refine ⟨hmean.intervalIntegrable_of_Icc (by norm_num), hh.trans ?_⟩
  have hmax : C1 ≤ chargeMassEnergyConstantGen (Module.finrank ℝ E) A := by
    have := le_max_right (0 : ℝ) C1
    unfold chargeMassEnergyConstantGen
    linarith only [this]
  exact mul_le_mul_of_nonneg_left (hFbound.trans hmax) hC

end RicciFlow.Bamler.Structure

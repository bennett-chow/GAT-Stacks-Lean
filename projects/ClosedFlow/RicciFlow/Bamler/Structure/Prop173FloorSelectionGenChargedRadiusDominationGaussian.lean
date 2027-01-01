/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedRadiusDominationPower
import RicciFlow.Bamler.Structure.StoppingWindowGaussianTail

/-! # Gaussian localization of the stopping-window kernel, every dimension

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_splitting_x_pp` (e). The ports of
`uniform_actual_stopping_window_gaussian_localization`,
`uniform_actual_stopping_window_gaussian_tail` and `kernel_rpow_one_sub_le_weighted` from
`finrank ℝ E = 4` to `0 < finrank ℝ E = n`:

* the Gaussian upper bound `kernel_gaussian_bounds` (any `n`) with the small-scale entropy
  gives `ρⁿ K(q, t; z, s) ≤ C e^{-d_s(w, z)²/(18ρ²)}` for an `H_n`-center `w`;
* interpolating with the kernel power bound `crDom_uniform_window_kernel_power_bound` at
  `λ = 1 - α/2` gives `ρⁿ K ≤ C K(p, 0; z, s)^{1-α} e^{-r d²/ρ²}`,
  `r = stoppingWindowGaussianDecayRate α`;
* outside the P-star ball of radius `L ρ`, `d ≥ L ρ/2` gives the factor `e^{-(r/4) L²}`;
* `K(p, 0)^{1-α} ≤ (16π)^{nα/2} K(p, 0) e^{α f}` on `[-4, -1/2]`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Variance RicciFlow.Bamler.Transport RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

private theorem crDom_interpolate {x U V θ : ℝ}
    (hx : 0 < x) (hθ : θ ∈ Icc (0 : ℝ) 1) (hU : x ≤ U) (hV : x ≤ V) :
    x ≤ U ^ θ * V ^ (1 - θ) := by
  calc
    x = x ^ θ * x ^ (1 - θ) := by
      rw [← Real.rpow_add hx, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hx.le hU hθ.1)
      (Real.rpow_le_rpow hx.le hV (sub_nonneg.mpr hθ.2))
      (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (hx.le.trans hU) _)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The window Gaussian bound at an `H_n`-center, dimension `n`. -/
private theorem ClosedUnitRicciSource.crDom_window_gaussian_bound
    (hn : 0 < Module.finrank ℝ E) (A F : ℝ) {c₀ : ℝ} (hc₀ : c₀ ∈ Ioc (0 : ℝ) 1)
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t ρ s : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 10))
    (hage : t - s ∈ Icc (c₀ * ρ ^ 2) (2 * ρ ^ 2)) (q : X.data.M)
    (hpotential : kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F)
    (w : X.data.M) (hw : IsHnCenter X.data.S.base.metric X.kernel q t s w) (z : X.data.M) :
    ρ ^ Module.finrank ℝ E * X.kernel q t z s ≤
      (gaussianKernelBound (Module.finrank ℝ E) (-1) 1 *
          Real.exp (potentialSublevelEntropyBudgetGen (Module.finrank ℝ E) A F) /
          c₀ ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        Real.exp (-(riemannianEDistOf (X.data.S.base.metric s) w z).toReal ^ 2 /
          (18 * ρ ^ 2)) := by
  let S := X.data.S
  let K := X.kernel
  let a := X.kernelStart
  let d := Module.finrank ℝ E
  let e : ℝ := (d : ℝ) / 2
  let Y := potentialSublevelEntropyBudgetGen d A F
  let G := gaussianKernelBound d (-1) 1
  let r := (riemannianEDistOf (S.base.metric s) w z).toReal
  have he : 0 ≤ e := by positivity
  have hcpos : 0 < c₀ := hc₀.1
  have hρpos : 0 < ρ := hρ.1
  have hτ : 0 < t - s := (mul_pos hcpos (sq_pos_of_pos hρ.1)).trans_le hage.1
  have hst : s < t := sub_pos.mp hτ
  have hρsq : ρ ^ 2 ≤ 1 / 100 := by
    nlinarith only [hρ.1, hρ.2, mul_nonneg hρ.1.le (sub_nonneg.mpr hρ.2)]
  have hτsmall : t - s ≤ 1 / 10 := by linarith only [hage.2, hρsq]
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : a ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    dsimp only [a]
    linarith only [hh, hinv]
  have hsband : s ∈ Icc (-3 : ℝ) (-1) := by
    constructor <;> linarith only [ht.1, ht.2, hτ, hτsmall]
  have has : a ≤ s := by linarith only [ha4, hsband.1]
  have ht0 : t < 0 := by linarith only [ht.2]
  have hK : IsEvolvingHeatKernel S.base.metric a 0 K := by
    simpa only [S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hscalar (x : X.data.M) : (-1 : ℝ) ≤ metricScalarAt (S.base.metric s) x := by
    have hb : s ∈ Icc (splittingStart X.time δ 1) (splittingEnd X.time δ 1) := by
      simp only [splittingStart, splittingEnd, htime, one_pow, mul_one, zero_sub]
      constructor <;> linarith only [hsband.1, hsband.2, hinv, hδ.2]
    have hh := hstatic.scalar_lower s hb x
    simp only [one_pow, inv_one, mul_one] at hh
    exact (by linarith only [hδ.2] : (-1 : ℝ) ≤ -δ).trans hh
  have hR (x : X.data.M) : -1 / (t - s) ≤ metricScalarAt (S.base.metric s) x :=
    ((div_le_iff₀ hτ).mpr (by linarith only [hτsmall])).trans (hscalar x)
  have hcut : Real.exp (-F / 4) / 2 ≤ Real.exp
      (-kernelPotential S.base.metric K t 0 X.data.basepoint q / 4) := by
    exact (div_le_self (Real.exp_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans
      (Real.exp_le_exp.mpr (by linarith only [hpotential]))
  have hNq := X.crDom_entropy_lower_small_scale hn A F htime hδ ha hJ hN hstatic ht q hcut
    hτ hτsmall
  have hNq' : -Y ≤ pointedNashEntropy S.base.metric K s t q := by
    simpa only [sub_sub_cancel] using hNq
  have hh := (kernel_gaussian_bounds S X.data.isSolution hK hg hflow hcarrier has hst ht0.le
    hn (-1 / (t - s)) hR (by norm_num : (0 : ℝ) < 1) q).1 w hw z
  have hparam : (-1 / (t - s)) * (t - s) = -1 := div_mul_cancel₀ _ hτ.ne'
  rw [hparam] at hh
  have hG : 0 < G := gaussianKernelBound_pos hn (-1) 1
  have h1 : ρ ^ d * (t - s) ^ (-e) ≤ 1 / c₀ ^ e := by
    rw [Real.rpow_neg hτ.le, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hτ _) (Real.rpow_pos_of_pos hcpos _), one_mul]
    have hpow := Real.rpow_le_rpow (by positivity) hage.1 he
    rw [Real.mul_rpow hcpos.le (sq_nonneg _), crDom_sq_rpow_half hρ.1.le d] at hpow
    linarith only [hpow]
  have h2 : Real.exp (-pointedNashEntropy S.base.metric K s t q) ≤ Real.exp Y :=
    Real.exp_le_exp.mpr (by linarith only [hNq'])
  have h3 : Real.exp (-r ^ 2 / ((8 + 1) * (t - s))) ≤ Real.exp (-r ^ 2 / (18 * ρ ^ 2)) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff₀ (by linarith only [hτ] : 0 < (8 + 1) * (t - s))
      (by positivity : 0 < 18 * ρ ^ 2)).mpr
    exact mul_le_mul_of_nonpos_left (by linarith only [hage.2] : (8 + 1) * (t - s) ≤ 18 * ρ ^ 2)
      (neg_nonpos.mpr (sq_nonneg r))
  have hc1 : 0 ≤ 1 / c₀ ^ e := div_nonneg zero_le_one (Real.rpow_nonneg hcpos.le _)
  have hρτ : 0 ≤ ρ ^ d * (t - s) ^ (-e) :=
    mul_nonneg (pow_nonneg hρ.1.le _) (Real.rpow_nonneg hτ.le _)
  calc ρ ^ Module.finrank ℝ E * X.kernel q t z s
      ≤ ρ ^ d * (G * (t - s) ^ (-e) * Real.exp (-pointedNashEntropy S.base.metric K s t q) *
          Real.exp (-r ^ 2 / ((8 + 1) * (t - s)))) :=
        mul_le_mul_of_nonneg_left hh (pow_nonneg hρ.1.le _)
    _ = G * (ρ ^ d * (t - s) ^ (-e)) * Real.exp (-pointedNashEntropy S.base.metric K s t q) *
          Real.exp (-r ^ 2 / ((8 + 1) * (t - s))) := by ring
    _ ≤ G * (1 / c₀ ^ e) * Real.exp Y * Real.exp (-r ^ 2 / (18 * ρ ^ 2)) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hG.le) h2 (Real.exp_nonneg _)
          (mul_nonneg hG.le hc1)) h3 (Real.exp_nonneg _)
          (mul_nonneg (mul_nonneg hG.le hc1) (Real.exp_nonneg _))
    _ = _ := by ring

/-- **Gaussian localization, dimension `n`.** For `α ∈ (0, 1/2]` there is `C > 0`, chosen before
the row, with `ρⁿ K(q, t; z, s) ≤ C K(p, 0; z, s)^{1-α} e^{-r d_s(w, z)²/ρ²}` at every
`H_n`-center `w` of the window. -/
theorem crDom_uniform_window_gaussian_localization
    (hn : 0 < Module.finrank ℝ E) (A F : ℝ) {c₀ α : ℝ}
    (hc₀ : c₀ ∈ Ioc (0 : ℝ) 1) (hα : α ∈ Ioc (0 : ℝ) (1 / 2)) :
    0 < stoppingWindowGaussianDecayRate α ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
      ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) (1 / 8) →
      X.kernelStart ≤ splittingStart X.time δ 1 →
      Icc X.kernelStart X.time ⊆ X.domain.regular → -A ≤ X.entropy → X.almostStatic δ →
      ∀ {t ρ s : ℝ}, t ∈ Icc (-2 : ℝ) (-1) → ρ ∈ Ioc (0 : ℝ) (1 / 10) →
      t - s ∈ Icc (c₀ * ρ ^ 2) (2 * ρ ^ 2) → ∀ q : X.data.M,
      kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F →
      ∀ w : X.data.M, IsHnCenter X.data.S.base.metric X.kernel q t s w →
      ∀ z : X.data.M, ρ ^ Module.finrank ℝ E * X.kernel q t z s ≤
        C * X.kernel X.data.basepoint 0 z s ^ (1 - α) *
          Real.exp (-stoppingWindowGaussianDecayRate α *
            (riemannianEDistOf (X.data.S.base.metric s) w z).toReal ^ 2 / ρ ^ 2) := by
  let lam := 1 - α / 2
  let θ := (1 - α) / lam
  have hlam : lam ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [lam]; constructor <;> linarith only [hα.1, hα.2]
  have hθ0 : 0 < θ := div_pos (by linarith only [hα.2]) hlam.1
  have hθ1 : θ < 1 := (div_lt_one hlam.1).mpr (by dsimp only [lam]; linarith only [hα.1])
  have hθlam : lam * θ = 1 - α := by dsimp only [θ]; field_simp [hlam.1.ne']
  have hrate : (1 - θ) / 18 = stoppingWindowGaussianDecayRate α := by
    dsimp only [stoppingWindowGaussianDecayRate]
    apply (div_eq_div_iff (by norm_num : (18 : ℝ) ≠ 0)
      (mul_ne_zero (by norm_num) hlam.1.ne')).mpr
    change (1 - θ) * (36 * lam) = α * 18
    have hleq : lam = 1 - α / 2 := rfl
    nlinarith only [hθlam, hleq]
  have hratepos : 0 < stoppingWindowGaussianDecayRate α := by
    rw [← hrate]
    exact div_pos (sub_pos.mpr hθ1) (by norm_num)
  obtain ⟨CP, hCP, hpower⟩ := crDom_uniform_window_kernel_power_bound.{u, uE} (E := E) hn A F
    hc₀ hlam
  let CG := gaussianKernelBound (Module.finrank ℝ E) (-1) 1 *
    Real.exp (potentialSublevelEntropyBudgetGen (Module.finrank ℝ E) A F) /
    c₀ ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hCG : 0 < CG := div_pos (mul_pos (gaussianKernelBound_pos hn (-1) 1) (Real.exp_pos _))
    (Real.rpow_pos_of_pos hc₀.1 _)
  let C := CP ^ θ * CG ^ (1 - θ)
  refine ⟨hratepos, C, mul_pos (Real.rpow_pos_of_pos hCP _) (Real.rpow_pos_of_pos hCG _), ?_⟩
  intro X htime δ hδ ha hJ hN hstatic t ρ s ht hρ hage q hpotential w hw z
  have hp := hpower X htime hδ ha hJ hN hstatic ht hρ hage q hpotential z
  have hg := X.crDom_window_gaussian_bound hn A F hc₀ htime ⟨hδ.1, by linarith only [hδ.2]⟩
    ha hJ hN hstatic ht hρ hage q hpotential w hw z
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hρsq : ρ ^ 2 ≤ 1 / 100 := by
    nlinarith only [hρ.1, hρ.2, mul_nonneg hρ.1.le (sub_nonneg.mpr hρ.2)]
  have hsbound : -3 ≤ s := by linarith only [ht.1, hage.2, hρsq]
  have has : X.kernelStart ≤ s := by linarith only [ha4, hsbound]
  have hst : s < t := by nlinarith only [hage.1, mul_pos hc₀.1 (sq_pos_of_pos hρ.1)]
  have htT : t ≤ X.time := by rw [htime]; linarith only [ht.2]
  have hx : 0 < ρ ^ Module.finrank ℝ E * X.kernel q t z s := mul_pos (pow_pos hρ.1 _)
    (X.isKernel.positive s t has hst htT q z)
  have hk0 : 0 < X.kernel X.data.basepoint 0 z s := by
    have hh := X.isKernel.positive s X.time has (hst.trans_le htT) le_rfl X.data.basepoint z
    simpa only [htime] using hh
  have hi := crDom_interpolate hx ⟨hθ0.le, hθ1.le⟩ hp hg
  rw [Real.mul_rpow hCP.le (Real.rpow_nonneg hk0.le _),
    ← Real.rpow_mul hk0.le, hθlam,
    Real.mul_rpow hCG.le (Real.exp_nonneg _), ← Real.exp_mul] at hi
  have hexponent : (-(riemannianEDistOf (X.data.S.base.metric s) w z).toReal ^ 2 /
      (18 * ρ ^ 2)) * (1 - θ) = -stoppingWindowGaussianDecayRate α *
        (riemannianEDistOf (X.data.S.base.metric s) w z).toReal ^ 2 / ρ ^ 2 := by
    rw [← hrate]
    ring
  rw [hexponent] at hi
  convert hi using 1; dsimp only [C]; ring

/-- **Gaussian tail, dimension `n`.** Outside the admitted P-star neighborhood of radius `L ρ`
(`L ≥ 2√(2 H_n) + 2`), `ρⁿ K(q, t; z, s) ≤ C K(p, 0; z, s)^{1-α} e^{-(r/4) L²}`. -/
theorem crDom_uniform_window_gaussian_tail
    (hn : 0 < Module.finrank ℝ E) (A F : ℝ) {c₀ α : ℝ}
    (hc₀ : c₀ ∈ Ioc (0 : ℝ) 1) (hα : α ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
      ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) (1 / 8) →
      X.kernelStart ≤ splittingStart X.time δ 1 →
      Icc X.kernelStart X.time ⊆ X.domain.regular → -A ≤ X.entropy → X.almostStatic δ →
      ∀ {t ρ s : ℝ} (_ht : t ∈ Icc (-2 : ℝ) (-1)) (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 10)),
      t - s ∈ Icc (c₀ * ρ ^ 2) (2 * ρ ^ 2) → ∀ q : X.data.M,
      kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F →
      ∀ (L : ℝ) (hL : 2 * Real.sqrt (2 * Hn (Module.finrank ℝ E)) + 2 ≤ L),
      X.kernelStart ≤ t - (L * ρ) ^ 2 →
      ∀ w : X.data.M, IsHnCenter X.data.S.base.metric X.kernel q t s w →
      ∀ z : X.data.M, (z, s) ∉ kernelParabolicNeighborhood X.isKernel (q, t)
        ⟨L * ρ, mul_nonneg (by
          linarith only [hL, Real.sqrt_nonneg (2 * Hn (Module.finrank ℝ E))]) hρ.1.le⟩
        ⟨(L * ρ) ^ 2, sq_nonneg _⟩ ⟨(L * ρ) ^ 2, sq_nonneg _⟩ →
      ρ ^ Module.finrank ℝ E * X.kernel q t z s ≤
        C * X.kernel X.data.basepoint 0 z s ^ (1 - α) *
          Real.exp (-(stoppingWindowGaussianDecayRate α / 4) * L ^ 2) := by
  obtain ⟨hrate, C, hC, hgaussian⟩ :=
    crDom_uniform_window_gaussian_localization.{u, uE} (E := E) hn A F hc₀ hα
  refine ⟨C, hC, ?_⟩
  intro X htime δ hδ ha hJ hN hstatic t ρ s ht hρ hage q hpotential L hL href w hw z hout
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hρsq : ρ ^ 2 ≤ 1 / 100 := by
    nlinarith only [hρ.1, hρ.2, mul_nonneg hρ.1.le (sub_nonneg.mpr hρ.2)]
  have has : X.kernelStart ≤ s := by linarith only [ha4, ht.1, hage.2, hρsq]
  have hst : s < t := by nlinarith only [hage.1, mul_pos hc₀.1 (sq_pos_of_pos hρ.1)]
  have htb : t ≤ X.time := by rw [htime]; linarith only [ht.2]
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hSR : ∀ r ∈ Ioo X.kernelStart X.time,
      ∀ (x : X.data.M) (v : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (X.data.S.base.metric r) x v v ≤
        deriv (fun u => (X.data.S.base.metric u).inner x v v) r := by
    intro r hr x v
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨r, hJ (Ioo_subset_Icc_self hr)⟩ x v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hdist := distance_center_ge_half_radius_of_not_mem_kernelParabolicNeighborhood
    X.isKernel hg hSR hρ.1 hL has hst htb hage.2 href q w z hw hout
  let d := (riemannianEDistOf (X.data.S.base.metric s) w z).toReal
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hL0 : 0 ≤ L := by linarith only [hL, Real.sqrt_nonneg (2 * Hn (Module.finrank ℝ E))]
  have hsq := (sq_le_sq₀ (div_nonneg (mul_nonneg hL0 hρ.1.le) (by norm_num)) hd0).mpr hdist
  have hratio : L ^ 2 / 4 ≤ d ^ 2 / ρ ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hρ.1)).mpr
    nlinarith only [hsq]
  have hexp : Real.exp (-stoppingWindowGaussianDecayRate α * d ^ 2 / ρ ^ 2) ≤
      Real.exp (-(stoppingWindowGaussianDecayRate α / 4) * L ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonpos_left hratio (neg_nonpos.mpr hrate.le)
    calc
      _ = -stoppingWindowGaussianDecayRate α * (d ^ 2 / ρ ^ 2) := by ring
      _ ≤ -stoppingWindowGaussianDecayRate α * (L ^ 2 / 4) := hh
      _ = _ := by ring
  have hk0 : 0 ≤ X.kernel X.data.basepoint 0 z s := by
    have hh := (X.isKernel.positive s X.time has (hst.trans_le htb) le_rfl X.data.basepoint z).le
    simpa only [htime] using hh
  exact (hgaussian X htime hδ ha hJ hN hstatic ht hρ hage q hpotential w hw z).trans
    (mul_le_mul_of_nonneg_left hexp (mul_nonneg hC.le (Real.rpow_nonneg hk0 _)))

/-- **Kernel power against the macro weight, dimension `n`.** On `[-4, -1/2]`,
`K(p, 0; z, s)^{1-α} ≤ (16π)^{nα/2} K(p, 0; z, s) e^{α f(z, s)}`. -/
theorem ClosedUnitRicciSource.crDom_kernel_rpow_one_sub_le_weighted
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    {s : ℝ} (has : X.kernelStart ≤ s) (hs : s ∈ Icc (-4 : ℝ) (-1 / 2)) (z : X.data.M) :
    X.kernel X.data.basepoint 0 z s ^ (1 - α) ≤
      (16 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2 * α) *
        (X.kernel X.data.basepoint 0 z s *
          Real.exp (α * kernelPotential X.data.S.base.metric X.kernel s 0
            X.data.basepoint z)) := by
  have hs0 : s < 0 := by linarith only [hs.2]
  have hK : 0 < X.kernel X.data.basepoint 0 z s := by
    have hh := X.isKernel.positive s X.time has (by rw [htime]; exact hs0) le_rfl
      X.data.basepoint z
    simpa only [htime] using hh
  have hpi := Real.pi_pos
  have hP : 0 < 4 * Real.pi * (0 - s) := by
    have : 0 < 0 - s := by linarith only [hs0]
    positivity
  have heq : X.kernel X.data.basepoint 0 z s ^ (1 - α) =
      (4 * Real.pi * (0 - s)) ^ ((Module.finrank ℝ E : ℝ) / 2 * α) *
        (X.kernel X.data.basepoint 0 z s *
          Real.exp (α * kernelPotential X.data.S.base.metric X.kernel s 0
            X.data.basepoint z)) := by
    rw [kernelPotential, Real.rpow_def_of_pos hK, Real.rpow_def_of_pos hP]
    conv_rhs => rw [← Real.exp_log hK]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [Real.log_exp]
    ring
  rw [heq]
  have hPle : 4 * Real.pi * (0 - s) ≤ 16 * Real.pi := by nlinarith only [hpi, hs.1]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hK.le (Real.exp_pos _).le)
  exact Real.rpow_le_rpow hP.le hPle (mul_nonneg (by positivity) hα.1)

end RicciFlow.Bamler.Structure

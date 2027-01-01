/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550EntropyLineConstancyChildren
import RicciFlow.Bamler.Structure.Thm1560SlabKernelProof
import RicciFlow.Bamler.Structure.Thm1560RegularStarDischarged

/-! # Theorem 15.50 (v): the interval-integrability line child, over `σ`-measurability

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v),
TeX lines 5398–5430. This file proves `Thm1550LineTruncIntegrableStatement`
(`Thm1550EntropyLineConstancyChildren.lean`) over one named child,
`Thm1550LineTruncSliceMeasurableStatement` (measurability of the truncated slice integral in
the lag `σ`).

* `elc1550A_integrand_abs_le` (real analysis): where the level cutoff `ψ_δ((4πσ)^{n/2} K)` is
  nonzero, `K ≥ δ (4πτ)^{-n/2}`; with `K ≤ Kmax` the integrand is bounded by
  `elc1550ABound n δ τ Kmax`.
* `elc1550A_truncSlice_abs_le`: the same bound for the slice integral (probability measure).
* `thm1550LineTruncIntegrable_of_measurable`: the kernel bound on the slab
  `[t - τ, t - τ/2]` is the closed `thm1560SlabKernelBound thm1560LimitGaussianUpper_closed`
  (Bamler III `Lem_limit_HK_bound`(a)); bounded and measurable on `(τ/2, τ]` gives integrable.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Real analysis -/

/-- `|log x| ≤ |log lo| + |log hi|` for `0 < lo ≤ x ≤ hi`. -/
theorem elc1550A_abs_log_le {lo x hi : ℝ} (hlo : 0 < lo) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    |Real.log x| ≤ |Real.log lo| + |Real.log hi| := by
  have a1 : Real.log lo ≤ Real.log x := Real.log_le_log hlo h1
  have a2 : Real.log x ≤ Real.log hi := Real.log_le_log (hlo.trans_le h1) h2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log lo), abs_nonneg (Real.log hi)]
  · linarith [le_abs_self (Real.log hi), abs_nonneg (Real.log lo)]

/-- The uniform bound of the truncated slice integrand on `σ ∈ [τ/2, τ]`. -/
def elc1550ABound (n : ℕ) (δ τ Kmax : ℝ) : ℝ :=
  (|Real.log (δ / (4 * Real.pi * τ) ^ ((n : ℝ) / 2))| + |Real.log Kmax|) +
    (n : ℝ) / 2 * (|Real.log (2 * Real.pi * τ)| + |Real.log (4 * Real.pi * τ)|)

theorem elc1550ABound_nonneg (n : ℕ) (δ τ Kmax : ℝ) : 0 ≤ elc1550ABound n δ τ Kmax := by
  unfold elc1550ABound
  have : 0 ≤ (n : ℝ) / 2 := by positivity
  positivity

/-- **The pointwise bound of the truncated integrand.** -/
theorem elc1550A_integrand_abs_le {n : ℕ} {δ τ σ K Kmax wv : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hσ : σ ∈ Icc (τ / 2) τ) (hwv : |wv| ≤ 1) (hK : 0 < K → K ≤ Kmax) :
    |(-Real.log K - (n : ℝ) / 2 * Real.log (4 * Real.pi * σ)) *
        elc1550LevelCut δ ((4 * Real.pi * σ) ^ ((n : ℝ) / 2) * K) * wv| ≤
      elc1550ABound n δ τ Kmax := by
  set ψ := elc1550LevelCut δ ((4 * Real.pi * σ) ^ ((n : ℝ) / 2) * K) with hψdef
  by_cases hψ : ψ = 0
  · rw [hψ, mul_zero, zero_mul, abs_zero]
    exact elc1550ABound_nonneg n δ τ Kmax
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hc : 0 < (4 * Real.pi * σ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hδK : δ < (4 * Real.pi * σ) ^ ((n : ℝ) / 2) * K := by
    by_contra hle
    push Not at hle
    apply hψ
    rw [hψdef, elc1550LevelCut]
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      hδ.le)
  have hK0 : 0 < K := pos_of_mul_pos_right (hδ.trans hδK) hc.le
  have hC' : (4 * Real.pi * σ) ^ ((n : ℝ) / 2) ≤ (4 * Real.pi * τ) ^ ((n : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos, hσ.2]) (by positivity)
  have hC'0 : 0 < (4 * Real.pi * τ) ^ ((n : ℝ) / 2) := hc.trans_le hC'
  have hKmin : δ / (4 * Real.pi * τ) ^ ((n : ℝ) / 2) ≤ K := by
    rw [div_le_iff₀ hC'0]
    nlinarith
  have hlogK := elc1550A_abs_log_le (div_pos hδ hC'0) hKmin (hK hK0)
  have hlogσ : |Real.log (4 * Real.pi * σ)| ≤
      |Real.log (2 * Real.pi * τ)| + |Real.log (4 * Real.pi * τ)| :=
    elc1550A_abs_log_le (by positivity) (by nlinarith [Real.pi_pos, hσ.1])
      (by nlinarith [Real.pi_pos, hσ.2])
  have hψ1 : |ψ| ≤ 1 := by
    have h0 : 0 ≤ ψ := Real.smoothTransition.nonneg _
    have h1 : ψ ≤ 1 := Real.smoothTransition.le_one _
    rw [abs_le]
    exact ⟨by linarith, h1⟩
  have hn : 0 ≤ (n : ℝ) / 2 := by positivity
  have hX : |-Real.log K - (n : ℝ) / 2 * Real.log (4 * Real.pi * σ)| ≤
      elc1550ABound n δ τ Kmax := by
    unfold elc1550ABound
    calc |-Real.log K - (n : ℝ) / 2 * Real.log (4 * Real.pi * σ)|
        ≤ |-Real.log K| + |(n : ℝ) / 2 * Real.log (4 * Real.pi * σ)| := abs_sub _ _
      _ = |Real.log K| + (n : ℝ) / 2 * |Real.log (4 * Real.pi * σ)| := by
          rw [abs_neg, abs_mul, abs_of_nonneg hn]
      _ ≤ _ := add_le_add hlogK (mul_le_mul_of_nonneg_left hlogσ hn)
  rw [abs_mul, abs_mul]
  calc |-Real.log K - (n : ℝ) / 2 * Real.log (4 * Real.pi * σ)| * |ψ| * |wv|
      ≤ |-Real.log K - (n : ℝ) / 2 * Real.log (4 * Real.pi * σ)| * 1 * 1 := by
        gcongr
    _ ≤ _ := by rw [mul_one, mul_one]; exact hX

/-- A restriction of a probability measure has total real mass at most `1`. -/
theorem elc1550A_restrict_real_univ_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Set α) : (μ.restrict S).real univ ≤ 1 := by
  rw [measureReal_def, Measure.restrict_apply_univ]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

/-- **The truncated slice integral is bounded** on `σ ∈ [τ/2, τ]`, for weights `|w| ≤ 1` and a
kernel bound `K(z; ·) ≤ Kmax` on the regular slab `[𝔱(z) - τ, 𝔱(z) - τ/2]`. -/
theorem elc1550A_truncSlice_abs_le {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ)
    (w : F.SpaceTime → ℝ) (hw : ∀ y, |w y| ≤ 1) {δ : ℝ} (hδ : 0 < δ) (z : F.SpaceTime)
    {τ Kmax : ℝ} (hτ : 0 < τ)
    (hK : ∀ y : F.SpaceTime, y ∈ F.regularPart → (z.time : ℝ) - τ ≤ y.time →
      (y.time : ℝ) ≤ (z.time : ℝ) - τ / 2 → F.regularPartHeatKernel z y ≤ Kmax)
    {σ : ℝ} (hσ : σ ∈ Icc (τ / 2) τ) :
    |elc1550TruncSlice F n w δ z σ| ≤ elc1550ABound n δ τ Kmax := by
  unfold elc1550TruncSlice
  split_ifs with h
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := elc1550ABound n δ τ Kmax)
      (Eventually.of_forall fun y => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      refine elc1550A_integrand_abs_le hδ hτ hσ (hw _) fun hpos => ?_
      by_contra hcon
      have hmem : (⟨⟨_, h.2⟩, y⟩ : F.SpaceTime) ∈ F.regularPart ∧
          ((⟨⟨_, h.2⟩, y⟩ : F.SpaceTime).time : ℝ) < z.time := by
        by_contra hn
        rw [regularPartHeatKernel_of_not_mem hn] at hpos
        exact lt_irrefl _ hpos
      exact hcon (hK _ hmem.1 (by change (z.time : ℝ) - τ ≤ (z.time : ℝ) - σ; linarith [hσ.2])
        (by change (z.time : ℝ) - σ ≤ (z.time : ℝ) - τ / 2; linarith [hσ.1]))
    · have hB := elc1550ABound_nonneg n δ τ Kmax
      calc elc1550ABound n δ τ Kmax * _ ≤ elc1550ABound n δ τ Kmax * 1 :=
            mul_le_mul_of_nonneg_left (elc1550A_restrict_real_univ_le_one _ _) hB
        _ = _ := mul_one _
  · rw [abs_zero]
    exact elc1550ABound_nonneg n δ τ Kmax

/-! ## The child -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (measurability in the lag).** With the hypotheses of
`Thm1550LineTruncIntegrableStatement`: `σ ↦ elc1550TruncSlice (η_r) δ z σ` is a.e. strongly
measurable on `(τ/2, τ]`.

*Why true.* For `σ ∈ (τ/2, τ]` the slice time `t - σ ∈ (a, 0)`. Cover `ℛ` by countably many
regular charts (second countable) with a subordinate partition of unity `χ_j`. In a chart
`M' × I'` the slice integral is `∫_{M'} χ_j G(K) η_r K dg'_s`
(`comap_kernel_eq_withDensity_regularPartHeatKernel`), where `K` is continuous on the chart
(`contMDiffOn_regularPartHeatKernel`) and `η_r` is smooth (`Thm1560IsLimitCutoff` (b3)); the
integrand is jointly measurable and bounded (`elc1550A_truncSlice_abs_le`), so the chart integral
is measurable in `s` (Tonelli), and the countable sum is measurable. -/
def Thm1550LineTruncSliceMeasurableStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (hI' : R.times.OrdConnected) (hIn' : R.times.Nontrivial)
        (hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
        Thm1560IsLimitCutoff R hI' hIn' hcompat' 2 C₀ Rad η →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ τ : ℝ, 0 < τ → a < (t : ℝ) - τ →
      ∀ z : R.flow.Slice t, (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
      ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, 0 < r →
        AEStronglyMeasurable (fun σ => elc1550TruncSlice R.flow (Module.finrank ℝ E)
          (elc1550CutWeight R.flow (η r)) δ ⟨t, z⟩ σ) (volume.restrict (Ioc (τ / 2) τ))

/-! ## The proof -/

/-- **`Thm1550LineTruncIntegrableStatement` over the `σ`-measurability child.** -/
theorem thm1550LineTruncIntegrable_of_measurable {k : ℕ}
    (hMeas : Thm1550LineTruncSliceMeasurableStatement.{u} E k) :
    Thm1550LineTruncIntegrableStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 τ hτ hτa z hz δ hδ r hr
  have hm := hMeas Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
    hhess htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 τ hτ hτa z hz δ hδ r hr
  obtain ⟨Kmax, hKmax⟩ := thm1560SlabKernelBound thm1560LimitGaussianUpper_closed Y Z hlim φ R C
    hZ ⟨⟨t, z⟩, hz⟩ ((t : ℝ) - τ) ((t : ℝ) - τ / 2) (by change (t : ℝ) - τ / 2 < t; linarith)
  have hw : ∀ x, |elc1550CutWeight R.flow (η r) x| ≤ 1 := by
    intro x
    unfold elc1550CutWeight
    split_ifs with hx
    · have h01 := (hcd.2.2 r hr).1 ⟨x, hx⟩
      rw [abs_le]
      exact ⟨by linarith [h01.1], h01.2⟩
    · simp
  have hK : ∀ x : R.flow.SpaceTime, x ∈ R.flow.regularPart →
      (((⟨t, z⟩ : R.flow.SpaceTime)).time : ℝ) - τ ≤ x.time →
      (x.time : ℝ) ≤ (((⟨t, z⟩ : R.flow.SpaceTime)).time : ℝ) - τ / 2 →
      R.flow.regularPartHeatKernel ⟨t, z⟩ x ≤ Kmax :=
    fun x hx h1 h2 => hKmax ⟨x, hx⟩ h1 h2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  refine ⟨hm, HasFiniteIntegral.restrict_of_bounded (elc1550ABound (Module.finrank ℝ E) δ τ Kmax)
    measure_Ioc_lt_top ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun σ hσ => ?_))⟩
  rw [Real.norm_eq_abs]
  exact elc1550A_truncSlice_abs_le R.flow _ _ hw hδ _ hτ hK ⟨hσ.1.le, hσ.2⟩

end RicciFlow.Bamler.Structure

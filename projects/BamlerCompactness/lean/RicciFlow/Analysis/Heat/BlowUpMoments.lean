/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Short-time moment lemmas for the dimension bound

Generic real-analysis and measure-theory lemmas behind the direct second-moment proof of journal
Proposition 9.18 (Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
`Prop_H_dim_bound`; see the project notes).
Nothing here mentions metric flows or manifolds.

## Main results

- `mul_sub_le_of_hasDerivAt_le`: a nonnegative function on `(a, b)` with derivative `≤ -c` is
  at least `c (b - s)` at `s`.
- `abs_le_mul_sub_of_hasDerivAt`: a function on `(a, b)` with derivative bounded by `C` and limit
  `0` at `b⁻` is at most `C (b - s)` in absolute value at `s`.
- `lintegral_lintegral_ofReal_weight_sum_sq_sub`: the double integral identity
  `∫∫ w(a) w(b) Σ_k (u_k(a) - u_k(b))² = 2 (∫ w)(∫ w Σ_k u_k²) - 2 Σ_k (∫ w u_k)²`, as a lower
  integral of `ofReal`, for a finite measure.
- `sub_mul_le_integral_of_le_on`: a mass-splitting lower bound for `∫ L dμ` when `L ≥ A` on a
  set of mass at least `1 - ε` and `L ≥ -C` everywhere, for a measure of mass at most `1`.
- `tendsto_integral_of_forall_mem_nhds`: measures of mass at most `1` that eventually give mass
  at least `1 - ε` to every neighbourhood of `p` have integrals of bounded functions continuous
  at `p` tending to the value at `p`.
-/

open Set Filter MeasureTheory Topology
open scoped ENNReal

noncomputable section

namespace RicciFlow.Analysis.Heat.BlowUp

section ODE

/-- **One-sided growth from a derivative bound.** If `f ≥ 0` on `(a, b)` and `f` has derivative
at most `-c` at every point of `(a, b)`, then `c (b - s) ≤ f s` for `s ∈ (a, b)`. -/
theorem mul_sub_le_of_hasDerivAt_le {f f' : ℝ → ℝ} {a b c : ℝ}
    (hf : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) (hf' : ∀ s ∈ Ioo a b, f' s ≤ -c)
    (h0 : ∀ s ∈ Ioo a b, 0 ≤ f s) {s : ℝ} (hs : s ∈ Ioo a b) : c * (b - s) ≤ f s := by
  have hkey : ∀ σ ∈ Ioo s b, c * (σ - s) ≤ f s := by
    intro σ hσ
    have hsub : Icc s σ ⊆ Ioo a b := fun r hr => ⟨hs.1.trans_le hr.1, hr.2.trans_lt hσ.2⟩
    have hd : ∀ r ∈ Icc s σ, HasDerivAt (fun r => f r + c * r) (f' r + c) r := fun r hr => by
      have h := (hf r (hsub hr)).add ((hasDerivAt_id r).const_mul c)
      rw [mul_one] at h
      exact h
    have hanti : AntitoneOn (fun r => f r + c * r) (Icc s σ) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc s σ) ?_ ?_ ?_
      · exact fun r hr => (hd r hr).continuousAt.continuousWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        exact (hd r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        rw [(hd r (Ioo_subset_Icc_self hr)).deriv]
        linarith [hf' r (hsub (Ioo_subset_Icc_self hr))]
    have h := hanti ⟨le_rfl, hσ.1.le⟩ ⟨hσ.1.le, le_rfl⟩ hσ.1.le
    have hσ0 := h0 σ (hsub ⟨hσ.1.le, le_rfl⟩)
    simp only at h
    nlinarith
  have hlim : Tendsto (fun σ => c * (σ - s)) (𝓝[<] b) (𝓝 (c * (b - s))) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto b).mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hs.2] with σ hσ using hkey σ hσ

/-- **Linear decay from a derivative bound and a limit.** If `|f'| ≤ C` on `(a, b)` and
`f → 0` at `b⁻`, then `|f s| ≤ C (b - s)` for `s ∈ (a, b)`. -/
theorem abs_le_mul_sub_of_hasDerivAt {f f' : ℝ → ℝ} {a b C : ℝ}
    (hf : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) (hf' : ∀ s ∈ Ioo a b, |f' s| ≤ C)
    (hlim : Tendsto f (𝓝[<] b) (𝓝 0)) {s : ℝ} (hs : s ∈ Ioo a b) : |f s| ≤ C * (b - s) := by
  have hkey : ∀ σ ∈ Ioo s b, |f s| ≤ |f σ| + C * (σ - s) := by
    intro σ hσ
    have hsub : Icc s σ ⊆ Ioo a b := fun r hr => ⟨hs.1.trans_le hr.1, hr.2.trans_lt hσ.2⟩
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := f') (C := C)
      (fun r hr => (hf r (hsub hr)).hasDerivWithinAt)
      (fun r hr => by rw [Real.norm_eq_abs]; exact hf' r (hsub (Ico_subset_Icc_self hr)))
      σ ⟨hσ.1.le, le_rfl⟩
    rw [Real.norm_eq_abs] at hmv
    have := abs_sub_abs_le_abs_sub (f s) (f σ)
    rw [abs_sub_comm] at hmv
    linarith
  have hlim' : Tendsto (fun σ => |f σ| + C * (σ - s)) (𝓝[<] b) (𝓝 (|0| + C * (b - s))) :=
    hlim.abs.add (((continuous_const.mul (continuous_id.sub continuous_const)).tendsto b).mono_left
      nhdsWithin_le_nhds)
  rw [abs_zero, zero_add] at hlim'
  refine ge_of_tendsto hlim' ?_
  filter_upwards [Ioo_mem_nhdsLT hs.2] with σ hσ using hkey σ hσ

end ODE

section DoubleIntegral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

omit [MeasurableSpace X] in
/-- The expansion of the weighted squared differences as a sum of products. -/
private theorem weight_sum_sq_sub_eq {ι : Type*} (s : Finset ι) (w : X → ℝ) (u : ι → X → ℝ)
    (a b : X) :
    w a * w b * ∑ k ∈ s, (u k a - u k b) ^ 2 =
      ∑ k ∈ s, (w a * u k a ^ 2 * w b - 2 * (w a * u k a) * (w b * u k b) +
        w a * (w b * u k b ^ 2)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The double integral identity.** For a finite measure, a weight `w ≥ 0` and finitely many
functions `u_k` with `w`, `w u_k` and `w u_k²` integrable,
`∫∫ w(a) w(b) Σ_k (u_k(a) - u_k(b))² = 2 (∫ w)(∫ w Σ_k u_k²) - 2 Σ_k (∫ w u_k)²`, read through
`ENNReal.ofReal` as a lower integral. -/
theorem lintegral_lintegral_ofReal_weight_sum_sq_sub {ι : Type*} (s : Finset ι) {w : X → ℝ}
    {u : ι → X → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw : Integrable w μ)
    (hwu : ∀ k ∈ s, Integrable (fun a => w a * u k a) μ)
    (hwu2 : ∀ k ∈ s, Integrable (fun a => w a * u k a ^ 2) μ) :
    ∫⁻ a, ∫⁻ b, ENNReal.ofReal (w a * w b * ∑ k ∈ s, (u k a - u k b) ^ 2) ∂μ ∂μ =
      ENNReal.ofReal (2 * (∫ a, w a ∂μ) * (∫ a, w a * ∑ k ∈ s, u k a ^ 2 ∂μ) -
        2 * ∑ k ∈ s, (∫ a, w a * u k a ∂μ) ^ 2) := by
  set W := ∫ a, w a ∂μ
  set M : ι → ℝ := fun k => ∫ a, w a * u k a ∂μ
  set Q : ι → ℝ := fun k => ∫ a, w a * u k a ^ 2 ∂μ
  have hnn (a b : X) : 0 ≤ w a * w b * ∑ k ∈ s, (u k a - u k b) ^ 2 :=
    mul_nonneg (mul_nonneg (hw0 a) (hw0 b)) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  -- the inner integral
  have hinner_int (a : X) :
      Integrable (fun b => w a * w b * ∑ k ∈ s, (u k a - u k b) ^ 2) μ := by
    simp_rw [weight_sum_sq_sub_eq s w u a]
    refine integrable_finsetSum _ fun k hk => ?_
    exact ((hw.const_mul _).sub ((hwu k hk).const_mul _)).add ((hwu2 k hk).const_mul _)
  have hinner_eq (a : X) : ∫ b, w a * w b * ∑ k ∈ s, (u k a - u k b) ^ 2 ∂μ =
      ∑ k ∈ s, (w a * u k a ^ 2 * W - 2 * (w a * u k a) * M k + w a * Q k) := by
    simp_rw [weight_sum_sq_sub_eq s w u a]
    rw [integral_finsetSum s (f := fun k b =>
      w a * u k a ^ 2 * w b - 2 * (w a * u k a) * (w b * u k b) + w a * (w b * u k b ^ 2))
      fun k hk =>
        ((hw.const_mul _).sub ((hwu k hk).const_mul _)).add ((hwu2 k hk).const_mul _)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_add, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul]
    · exact hw.const_mul _
    · exact (hwu k hk).const_mul _
    · exact (hw.const_mul _).sub ((hwu k hk).const_mul _)
    · exact (hwu2 k hk).const_mul _
  have hinner (a : X) : ∫⁻ b, ENNReal.ofReal (w a * w b * ∑ k ∈ s, (u k a - u k b) ^ 2) ∂μ =
      ENNReal.ofReal (∑ k ∈ s, (w a * u k a ^ 2 * W - 2 * (w a * u k a) * M k + w a * Q k)) := by
    rw [← hinner_eq a, ofReal_integral_eq_lintegral_ofReal (hinner_int a)
      (ae_of_all _ fun b => hnn a b)]
  simp_rw [hinner]
  -- the outer integral
  have hF_int : Integrable
      (fun a => ∑ k ∈ s, (w a * u k a ^ 2 * W - 2 * (w a * u k a) * M k + w a * Q k)) μ := by
    refine integrable_finsetSum _ fun k hk => ?_
    exact (((hwu2 k hk).mul_const _).sub (((hwu k hk).const_mul 2).mul_const _)).add
      (hw.mul_const _)
  have hF_nn (a : X) :
      0 ≤ ∑ k ∈ s, (w a * u k a ^ 2 * W - 2 * (w a * u k a) * M k + w a * Q k) := by
    rw [← hinner_eq a]
    exact integral_nonneg fun b => hnn a b
  rw [← ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ hF_nn)]
  congr 1
  rw [integral_finsetSum s (f := fun k a =>
    w a * u k a ^ 2 * W - 2 * (w a * u k a) * M k + w a * Q k) fun k hk =>
    (((hwu2 k hk).mul_const _).sub (((hwu k hk).const_mul 2).mul_const _)).add (hw.mul_const _)]
  have hsum_int : ∫ a, w a * ∑ k ∈ s, u k a ^ 2 ∂μ = ∑ k ∈ s, Q k := by
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum s hwu2
  rw [hsum_int]
  have hterm (k : ι) (hk : k ∈ s) :
      ∫ a, (w a * u k a ^ 2 * W - 2 * (w a * u k a) * M k + w a * Q k) ∂μ =
        Q k * W - 2 * M k * M k + W * Q k := by
    rw [integral_add, integral_sub, integral_mul_const, integral_mul_const, integral_mul_const,
      integral_const_mul]
    · exact (hwu2 k hk).mul_const _
    · exact ((hwu k hk).const_mul 2).mul_const _
    · exact ((hwu2 k hk).mul_const _).sub (((hwu k hk).const_mul 2).mul_const _)
    · exact hw.mul_const _
  rw [Finset.sum_congr rfl hterm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **A variance lower bound from moments.** For a finite measure, a weight `0 ≤ w ≤ 1`, functions
`u_k` with `w`, `w u_k`, `w u_k²` integrable, and a pair function `δ` with
`κ² w(a) w(b) Σ_k (u_k(a) - u_k(b))² ≤ δ(a, b)²` pointwise and `∫∫ δ² ≤ H'` (`H' ≥ 0`),
`κ² (2 (∫ w)(∫ w Σ_k u_k²) - 2 Σ_k (∫ w u_k)²) ≤ H'`. -/
theorem sq_mul_moments_le_of_lintegral_le {ι : Type*} (s : Finset ι) {w : X → ℝ}
    {u : ι → X → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw : Integrable w μ)
    (hwu : ∀ k ∈ s, Integrable (fun a => w a * u k a) μ)
    (hwu2 : ∀ k ∈ s, Integrable (fun a => w a * u k a ^ 2) μ) {δ : X → X → ℝ≥0∞} {κ H' : ℝ}
    (hpt : ∀ a b, ENNReal.ofReal (κ ^ 2 * (w a * w b * ∑ k ∈ s, (u k a - u k b) ^ 2)) ≤
      δ a b ^ 2)
    (hvar : ∫⁻ a, ∫⁻ b, δ a b ^ 2 ∂μ ∂μ ≤ ENNReal.ofReal H') (hH' : 0 ≤ H') :
    κ ^ 2 * (2 * (∫ a, w a ∂μ) * (∫ a, w a * ∑ k ∈ s, u k a ^ 2 ∂μ) -
      2 * ∑ k ∈ s, (∫ a, w a * u k a ∂μ) ^ 2) ≤ H' := by
  have hid := lintegral_lintegral_ofReal_weight_sum_sq_sub s hw0 hw hwu hwu2
  have hκ : (0 : ℝ) ≤ κ ^ 2 := sq_nonneg κ
  have h1 : ENNReal.ofReal (κ ^ 2) * ENNReal.ofReal (2 * (∫ a, w a ∂μ) *
      (∫ a, w a * ∑ k ∈ s, u k a ^ 2 ∂μ) - 2 * ∑ k ∈ s, (∫ a, w a * u k a ∂μ) ^ 2) ≤
      ENNReal.ofReal H' := by
    rw [← hid, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (lintegral_mono fun a => ?_) hvar
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun b => ?_
    rw [← ENNReal.ofReal_mul hκ]
    exact hpt a b
  rw [← ENNReal.ofReal_mul hκ, ENNReal.ofReal_le_ofReal_iff hH'] at h1
  exact h1

end DoubleIntegral

section MassSplit

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Mass splitting.** For a measure of mass at most `1`, if `L ≥ A` on a measurable set `U`
of mass at least `1 - ε` (`ε ≥ 0`) and `L ≥ -C` everywhere (`C ≥ 0`), then
`A - (|A| + C) ε ≤ ∫ L dμ`. -/
theorem sub_mul_le_integral_of_le_on {L : X → ℝ} {U : Set X} {A C ε : ℝ}
    (hμ : μ univ ≤ 1) (hU : MeasurableSet U) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hmass : ENNReal.ofReal (1 - ε) ≤ μ U) (hLU : ∀ x ∈ U, A ≤ L x) (hL : ∀ x, -C ≤ L x)
    (hint : Integrable L μ) : A - (|A| + C) * ε ≤ ∫ x, L x ∂μ := by
  have hfin : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  set mU := μ.real U
  set mV := μ.real Uᶜ
  have hsplit : ∫ x, L x ∂μ = ∫ x in U, L x ∂μ + ∫ x in Uᶜ, L x ∂μ :=
    (integral_add_compl hU hint).symm
  have hU1 : ∫ x in U, L x ∂μ ≥ A * mU := by
    have h := setIntegral_mono_on (integrableOn_const (μ := μ) (s := U) (C := A)
      (measure_ne_top _ _)) hint.integrableOn hU hLU
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
  have hU2 : ∫ x in Uᶜ, L x ∂μ ≥ -C * mV := by
    have h := setIntegral_mono_on (integrableOn_const (μ := μ) (s := Uᶜ) (C := -C)
      (measure_ne_top _ _)) hint.integrableOn hU.compl fun x _ => hL x
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
  have htot : mU + mV ≤ 1 := by
    have h := measureReal_add_measureReal_compl (μ := μ) hU
    have h1 : μ.real univ ≤ 1 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
    linarith
  have hmU : 1 - ε ≤ mU := by
    simp only [mU, measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hmass
  have hmU1 : mU ≤ 1 := by
    have : 0 ≤ mV := measureReal_nonneg
    linarith
  have hmV : mV ≤ ε := by linarith
  have hmV0 : 0 ≤ mV := measureReal_nonneg
  have hA : A * mU ≥ A - |A| * ε := by
    rcases le_or_gt 0 A with hA | hA
    · rw [abs_of_nonneg hA]; nlinarith
    · rw [abs_of_neg hA]; nlinarith
  nlinarith

end MassSplit

section Pairing

variable {X : Type*} [MeasurableSpace X] {μ : ℝ → Measure X}

/-- **Growth of a pairing from a Laplacian lower bound.** Let `P` have derivative
`-∫ Λ_σ dμ_σ` on `(s₀, t)` and `P ≥ 0` there, where each `μ_σ` has mass at most `1` and mass at
least `1 - ε` on `U`, `Λ_σ ≥ A` on `U` and `Λ_σ ≥ -C` everywhere. Then
`(A - (|A| + C) ε)(t - s) ≤ P s` on `(s₀, t)`. -/
theorem mul_sub_le_of_hasDerivAt_integral {Λ : ℝ → X → ℝ} {P : ℝ → ℝ} {s₀ t A C ε : ℝ}
    {U : Set X} (hd : ∀ σ ∈ Ioo s₀ t, HasDerivAt P (-∫ x, Λ σ x ∂μ σ) σ)
    (hP0 : ∀ σ ∈ Ioo s₀ t, 0 ≤ P σ) (hμ : ∀ σ ∈ Ioo s₀ t, μ σ univ ≤ 1)
    (hU : MeasurableSet U) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hmass : ∀ σ ∈ Ioo s₀ t, ENNReal.ofReal (1 - ε) ≤ μ σ U)
    (hΛU : ∀ σ ∈ Ioo s₀ t, ∀ x ∈ U, A ≤ Λ σ x) (hΛ : ∀ σ ∈ Ioo s₀ t, ∀ x, -C ≤ Λ σ x)
    (hint : ∀ σ ∈ Ioo s₀ t, Integrable (Λ σ) (μ σ)) {s : ℝ} (hs : s ∈ Ioo s₀ t) :
    (A - (|A| + C) * ε) * (t - s) ≤ P s := by
  refine mul_sub_le_of_hasDerivAt_le hd (fun σ hσ => ?_) hP0 hs
  exact neg_le_neg (sub_mul_le_integral_of_le_on (hμ σ hσ) hU hε hC (hmass σ hσ) (hΛU σ hσ)
    (hΛ σ hσ) (hint σ hσ))

/-- **Linear decay of a pairing.** Let `P` have derivative `-∫ Λ_σ dμ_σ` on `(s₀, t)` with
`|Λ_σ| ≤ C`, each `μ_σ` of mass at most `1`, and `P → 0` at `t⁻`. Then `|P s| ≤ C (t - s)`. -/
theorem abs_le_mul_sub_of_hasDerivAt_integral {Λ : ℝ → X → ℝ} {P : ℝ → ℝ} {s₀ t C : ℝ}
    (hd : ∀ σ ∈ Ioo s₀ t, HasDerivAt P (-∫ x, Λ σ x ∂μ σ) σ) (hC : 0 ≤ C)
    (hμ : ∀ σ ∈ Ioo s₀ t, μ σ univ ≤ 1) (hΛ : ∀ σ ∈ Ioo s₀ t, ∀ x, |Λ σ x| ≤ C)
    (hlim : Tendsto P (𝓝[<] t) (𝓝 0)) {s : ℝ} (hs : s ∈ Ioo s₀ t) :
    |P s| ≤ C * (t - s) := by
  refine abs_le_mul_sub_of_hasDerivAt hd (fun σ hσ => ?_) hlim hs
  have hfin : IsFiniteMeasure (μ σ) := ⟨(hμ σ hσ).trans_lt ENNReal.one_lt_top⟩
  rw [abs_neg]
  have h1 := norm_integral_le_of_norm_le_const (μ := μ σ) (C := C)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hΛ σ hσ x)
  rw [Real.norm_eq_abs] at h1
  have hu : (μ σ).real univ ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hμ σ hσ)
  exact h1.trans (mul_le_of_le_one_right hC hu)

end Pairing

section Concentration

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {α : Type*} {l : Filter α} {μ : α → Measure X}

/-- **Concentration implies convergence of integrals.** Let `μ_i` eventually have mass at most `1`
and,
for every neighbourhood `V` of `p` and every `ε > 0`, eventually give mass at least `1 - ε` to
`V`. Then for every measurable function `f` bounded by `B` and continuous at `p`,
`∫ f dμ_i → f p`. -/
theorem tendsto_integral_of_forall_mem_nhds {p : X} (hμ : ∀ᶠ i in l, μ i univ ≤ 1)
    (hconc : ∀ V ∈ 𝓝 p, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ENNReal.ofReal (1 - ε) ≤ μ i V)
    {f : X → ℝ} {B : ℝ} (hfm : Measurable f) (hfB : ∀ x, |f x| ≤ B) (hfp : ContinuousAt f p) :
    Tendsto (fun i => ∫ x, f x ∂μ i) l (𝓝 (f p)) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hfB p)
  rw [Metric.tendsto_nhds]
  intro ζ hζ
  -- an open neighbourhood on which `f` is within `ζ / 2` of `f p`
  obtain ⟨V, hV, hVo, hpV⟩ : ∃ V, V ⊆ {x | |f x - f p| < ζ / 2} ∧ IsOpen V ∧ p ∈ V := by
    have h : {x | |f x - f p| < ζ / 2} ∈ 𝓝 p := by
      have := hfp.eventually (Metric.ball_mem_nhds (f p) (half_pos hζ))
      filter_upwards [this] with x hx
      simpa [Real.dist_eq] using hx
    exact mem_nhds_iff.1 h
  set ε := ζ / (2 * (3 * B + 1)) with hεdef
  have hε : 0 < ε := div_pos hζ (by positivity)
  filter_upwards [hconc V (hVo.mem_nhds hpV) ε hε, hμ] with i hi hμi
  have hfin : IsFiniteMeasure (μ i) := ⟨hμi.trans_lt ENNReal.one_lt_top⟩
  have hint : Integrable f (μ i) :=
    Integrable.of_bound hfm.aestronglyMeasurable B (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hfB x)
  set m := (μ i).real univ
  have hm1 : m ≤ 1 := by
    simp only [m, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hμi)
  have hmV : 1 - ε ≤ (μ i).real V := by
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hi
  have hVm : (μ i).real V ≤ m := measureReal_mono (subset_univ V)
  have hVc : (μ i).real Vᶜ = m - (μ i).real V := by
    have := measureReal_add_measureReal_compl (μ := μ i) hVo.measurableSet
    linarith
  -- split `∫ (f - f p)` over `V` and `Vᶜ`
  have hg : Integrable (fun x => f x - f p) (μ i) := hint.sub (integrable_const _)
  have heq : ∫ x, f x ∂μ i - f p = ∫ x, (f x - f p) ∂μ i + f p * (m - 1) := by
    rw [integral_sub hint (integrable_const _), integral_const, smul_eq_mul]
    ring
  have h1 : |∫ x in V, (f x - f p) ∂μ i| ≤ ζ / 2 * (μ i).real V := by
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x hx => ?_
    rw [Real.norm_eq_abs]
    exact (hV hx).le
  have h2 : |∫ x in Vᶜ, (f x - f p) ∂μ i| ≤ 2 * B * (μ i).real Vᶜ := by
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x _ => ?_
    rw [Real.norm_eq_abs]
    calc |f x - f p| ≤ |f x| + |f p| := abs_sub _ _
      _ ≤ 2 * B := by linarith [hfB x, hfB p]
  have hsplit := integral_add_compl hVo.measurableSet hg
  have h3 : |f p * (m - 1)| ≤ B * ε := by
    rw [abs_mul]
    have : |m - 1| ≤ ε := by rw [abs_le]; constructor <;> linarith
    exact mul_le_mul (hfB p) this (abs_nonneg _) hB
  rw [Real.dist_eq, heq, ← hsplit]
  have hV1 : (μ i).real V ≤ 1 := hVm.trans hm1
  have hVc' : (μ i).real Vᶜ ≤ ε := by rw [hVc]; linarith
  have hB3 : 2 * B * ε + B * ε < ζ / 2 := by
    have h3B : (3 * B) * ε < ζ / 2 := by
      rw [hεdef]
      have hpos : 0 < 2 * (3 * B + 1) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    linarith
  calc |∫ x in V, (f x - f p) ∂μ i + ∫ x in Vᶜ, (f x - f p) ∂μ i + f p * (m - 1)|
      ≤ |∫ x in V, (f x - f p) ∂μ i| + |∫ x in Vᶜ, (f x - f p) ∂μ i| + |f p * (m - 1)| :=
        abs_add_three _ _ _
    _ ≤ ζ / 2 * 1 + 2 * B * ε + B * ε := by
        gcongr
        · exact h1.trans (mul_le_mul_of_nonneg_left hV1 (by positivity))
        · exact h2.trans (mul_le_mul_of_nonneg_left hVc' (by positivity))
    _ < ζ := by linarith

end Concentration

end RicciFlow.Analysis.Heat.BlowUp

end
